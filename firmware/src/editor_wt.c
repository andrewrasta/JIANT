/* SPDX-License-Identifier: GPL-3.0-only
 * Copyright (C) 2026 Juan Ignacio Antonucci (Juan Jiant) */
/* (WAVE, editor protocol 1.7) the user wavetables U1..U6: JIANT BYTE's protocol (web/EDITOR_PROTOCOL.md "1.7"), its
 * .jwt record (a 256-byte header, then the frames: 128 codes each), stored in flash 0xD0000..0xD7FFF:
 *   0xD0000..0xD5FFF  six table sectors, a table's codes in one (32 frames of 8 bits at most), the least erased free
 *                     one written; only when all six slots hold a table is a slot's own sector rewritten in place
 *                     (a power cut then loses that table, which lists as damaged)
 *   0xD6000 / 0xD7000 the directory, a storage.c A/B object (OBJ_WTDIR, its commit record last): each slot's header
 *                     as it came, its sector, a generation, each sector's erase count
 * A table is its slot's only once the directory commits (WT_END), so a power cut leaves the old table or the new one;
 * every table is checked again (its CRC) at power-on (wt_boot). MOVE and RENAME rewrite only the directory.
 * RAM: none of its own but a few bytes (wt, .pool): an upload's header and each request's directory are staged in
 * the main loop's staging RAM (project.c proj_wire_u, as the backup's: proj_wire_gen marks it rewritten).
 * Playing (eng_wave.c): the main loop (wt_poll) builds a table's eight frames into the part's line (comb_buf), the
 * frame k at POS k x 127 / 7 as BYTE's wt_user_frame builds a frame (its LUT, the gains, two stored frames blended),
 * then rounded to the line's int8; the audio waits for it (wv_t busy, the part held silent meanwhile). Not played (kept
 * and listed): the 16-bit format and the DRUM-W rows (an 8-bit table only plays). */
#define WT_NSLOT WV_NU                               /* six slots (eng_wave.c U1..U6) */
#define WT_NSEC 6u                                   /* table sectors */
#define WT_SEC(k) (0xD0000u + (k) * ST_SECTOR)
#define WT_HDR 256u
#define WT_FMAX 32u                                  /* frames a played table holds at most (8 bits: a sector) */
enum { ED_WT_LIST = 101, ED_WT_BEGIN, ED_WT_DATA, ED_WT_END, ED_WT_OP, ED_WT_GET };   /* (107..110 reserved) */
typedef struct {
    uint8_t hdr[WT_NSLOT][WT_HDR];                   /* each slot's .jwt header (as it came; RENAME its name) */
    uint8_t sec[WT_NSLOT], rsv[2];                   /* its sector (0xFF: empty) */
    uint16_t gen[WT_NSLOT];                          /* +1 each table written into it (WT_LIST) */
    uint32_t ers[WT_NSEC];                           /* each sector's erases (the least erased free one taken) */
} wt_dir_t;
#define WT_PIECE (proj_wire_u.raw + sizeof proj_wire_u.raw - 2u * WT_HDR)   /* a request's 256 bytes */
#define WT_PEND (proj_wire_u.raw + sizeof proj_wire_u.raw - WT_HDR)         /* an upload's header, until WT_END */
_Static_assert(WT_SEC(WT_NSEC) == 0xD6000u && sizeof(wt_dir_t) <= ST_PAYLOAD_MAX &&
               sizeof(wt_dir_t) + 2u * WT_HDR <= sizeof proj_wire_u.raw, "the wavetables' flash and staging");
static struct {
    uint8_t val, dmg, cur, put;                      /* bit s: slot s whole / damaged; the directory's copy; uploading */
    uint8_t sec[WT_NSLOT];                           /* slot s's sector (0xFF none) */
    uint8_t pslot, psec;                             /* the upload's slot and sector */
    uint32_t psize, pcrc, ppos, pusb, pms;           /* .. its size, CRC, next offset, USB session, last request */
} wt __attribute__((section(".pool")));

static uint32_t wt_rd32(const uint8_t *p)
{
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}
/* a .jwt v1 header as BYTE's reader checks it (magic, version, frames 1..64, 128 points, 8 or 16 bits, the encoding,
 * the size): its data bytes, 0 refused; FM: one sector at most */
static uint32_t wt_hdr_len(const uint8_t *h)
{
    uint32_t f = h[5], b = h[7], n = f * 16u * b;
    if (wt_rd32(h) != 0x3154574Au || h[4] != 1u || !f || f > 64u || h[6] != 7u || (b != 8u && b != 16u) || h[9] > 1u ||
        wt_rd32(h + 28) != n || n > ST_SECTOR)
        return 0;
    return n;
}
/* the CRC-32 running in *c over n code bytes of sector k (read in pieces): 0, or the read failed */
static int wt_codes_crc(uint32_t *c, uint32_t k, uint32_t n)
{
    uint8_t b[128];
    uint32_t o;
    for (o = 0; o < n; o += sizeof b) {
        uint32_t m = n - o < sizeof b ? n - o : sizeof b;
        if (st_read(WT_SEC(k) + o, b, m))
            return -1;
        *c = st_crc32_add(*c, b, m);
    }
    return 0;
}
/* slot s's state from its header h and sector k: whole (the header right, the CRC of bytes 32..end its own), played
 * (8 bits), damaged (a sector, not whole) */
static void wt_mark(uint32_t s, const uint8_t *h, uint32_t k)
{
    uint32_t m = 1u << s, n = k < WT_NSEC ? wt_hdr_len(h) : 0u, c = st_crc32_add(0xFFFFFFFFu, h + 32, WT_HDR - 32u);
    int ok = n && !wt_codes_crc(&c, k, n) && ~c == wt_rd32(h + 24);
    uint32_t f = irq_save();
    wt.sec[s] = (uint8_t)(k < WT_NSEC ? k : 0xFFu);
    wt.val = (uint8_t)(ok ? wt.val | m : wt.val & ~m);
    wt.dmg = (uint8_t)(k < WT_NSEC && !ok ? wt.dmg | m : wt.dmg & ~m);
    wt_play = (uint8_t)(ok && h[7] == 8u && h[5] <= WT_FMAX ? wt_play | m : wt_play & ~m);
    irq_restore(f);
}
/* power-on: the directory's current copy, every table checked */
static __attribute__((noinline)) void wt_boot(void)
{
    st_hdr_t h;
    int c = st_current(OBJ_WTDIR, &h);
    const wt_dir_t *d = (const wt_dir_t *)st_buf;
    uint32_t s;
    wt.val = wt.dmg = wt.put = 0;
    wt_play = 0;
    wt.cur = (uint8_t)(c < 0 ? 0 : c);
    for (s = 0; s < WT_NSLOT; s++)
        if (c < 0 || h.len != sizeof(wt_dir_t))
            wt.sec[s] = 0xFFu;
        else
            wt_mark(s, d->hdr[s], d->sec[s]);
}
/* the directory into the staging RAM (none in flash: a blank one); 0 when it cannot be read but a slot is stored */
static __attribute__((noinline)) wt_dir_t *wt_dir(void)
{
    wt_dir_t *d = (wt_dir_t *)proj_wire_u.raw;
    uint32_t s, any = 0;
    proj_wire_gen++;                                 /* (a backup's copy there: stale, editor_backup.c) */
    if (st_load(OBJ_WTDIR, d, sizeof *d) == (int)sizeof *d)
        return d;
    for (s = 0; s < WT_NSLOT; s++)
        any |= wt.sec[s] < WT_NSEC;
    memset(d, 0, sizeof *d);
    memset(d->sec, 0xFF, sizeof d->sec);
    return any ? 0 : d;
}
static uint32_t wt_save(const wt_dir_t *d)       /* rc 0, 4 the flash failed (the old directory stays) */
{
    st_hdr_t h;
    int c;
    if (st_save(OBJ_WTDIR, d, sizeof *d))
        return 4u;
    c = st_current(OBJ_WTDIR, &h);
    wt.cur = (uint8_t)(c < 0 ? 0 : c);
    return 0;
}
/* the parts' halves playing a slot of mask m: built again (wt_poll) */
static void wt_redo(uint32_t m)
{
    uint32_t ti, h, f = irq_save();
    for (ti = 0; ti < NTRK; ti++)
        for (h = 0; h < 2u; h++)
            if (wv[ti].want[h] > WT_NF && ((m >> (wv[ti].want[h] - 1u - WT_NF)) & 1u))
                wv[ti].have[h] = 0;
    irq_restore(f);
}
static __attribute__((noinline)) uint32_t wt_used(uint32_t s)              /* the parts whose A or B is slot s */
{
    uint32_t ti, n = 0;
    for (ti = 0; ti < NTRK; ti++)
        n += trk[ti].engine == ENGI_WAVE && (trk[ti].p[P_E0] == (int16_t)(WT_NF + s) || trk[ti].p[P_E4] == (int16_t)(WT_NF + s));
    return n;
}

/* BYTE's LUT (wt-device.h): code c as int16, LINEAR c x 256, MULAW (mu 7) WT_MU (-128: -32768) */
static const int16_t WT_MU[128] = {
    0, 77, 155, 234, 314, 396, 479, 564, 650, 737, 826, 917, 1008, 1102, 1197, 1293, 1391, 1491, 1592, 1695, 1800, 1906,
    2014, 2124, 2236, 2349, 2465, 2582, 2701, 2823, 2946, 3071, 3199, 3328, 3460, 3594, 3730, 3868, 4008, 4151, 4296, 4444,
    4594, 4747, 4902, 5059, 5219, 5382, 5548, 5716, 5887, 6061, 6238, 6417, 6600, 6785, 6974, 7166, 7361, 7559, 7761, 7965,
    8174, 8385, 8600, 8819, 9041, 9267, 9497, 9730, 9967, 10209, 10454, 10703, 10957, 11214, 11476, 11742, 12013, 12288,
    12567, 12851, 13140, 13434, 13732, 14035, 14344, 14657, 14976, 15300, 15629, 15964, 16304, 16650, 17001, 17359, 17722,
    18091, 18466, 18848, 19236, 19630, 20031, 20438, 20852, 21273, 21701, 22136, 22578, 23027, 23484, 23948, 24421, 24900,
    25388, 25884, 26388, 26900, 27421, 27950, 28488, 29035, 29591, 30156, 30731, 31315, 31909, 32512};
static int32_t wt_lut(int32_t c, uint32_t enc)
{
    return !enc ? c * 256 : c == -128 ? -32768 : c < 0 ? -WT_MU[-c] : WT_MU[c];
}
/* slot s's eight frames into F (the line's half): frame g as BYTE's wt_user_frame builds it at POS g x 127 / 7 (Q8,
 * rounded: the factory tables' grid), then rounded to int8 (the line's); 0, or the flash failed */
static int wt_grid(int8_t *F, uint32_t s)
{
    uint8_t hd[12], gn[WT_FMAX];
    int8_t a[WV_FN], b[WV_FN];
    uint32_t base = st_sector(OBJ_WTDIR, wt.cur) + ST_PAYLOAD_OFF + s * WT_HDR, nf, g, k;
    if (wt.sec[s] >= WT_NSEC || st_read(base, hd, sizeof hd) || st_read(base + 164u, gn, sizeof gn))
        return -1;
    nf = hd[5];
    if (!nf || nf > WT_FMAX)
        return -1;
    for (g = 0; g < 8u; g++) {
        uint32_t p = (g * 127u * 256u + 3u) / 7u, q = p * (nf - 1u) * 16u / 127u, i = q >> 12, j = i + 1u < nf ? i + 1u : i;
        int32_t fr = (int32_t)(q & 4095u);
        if (st_read(WT_SEC(wt.sec[s]) + i * WV_FN, a, WV_FN) || st_read(WT_SEC(wt.sec[s]) + j * WV_FN, b, WV_FN))
            return -1;
        for (k = 0; k < WV_FN; k++) {
            int32_t x = (wt_lut(a[k], hd[9]) * (int32_t)(gn[i] + 1u)) >> 8, y = (wt_lut(b[k], hd[9]) * (int32_t)(gn[j] + 1u)) >> 8;
            int32_t v = (int16_t)(x + (((y - x) * fr) >> 12));
            F[g * WV_FN + k] = (int8_t)clamp((v + 128) >> 8, -128, 127);
        }
    }
    return 0;
}
/* main loop: a part's half that asks for a user table it does not have, built (one a pass); the audio meanwhile
 * leaves the half alone (busy) and holds the part silent */
static __attribute__((noinline)) void wt_poll(void)
{
    uint32_t ti, h;
    for (ti = 0; ti < NTRK; ti++)
        for (h = 0; h < 2u; h++) {
            wv_t *w = &wv[ti];
            uint32_t want = w->want[h], s = want - 1u - WT_NF, f;
            int bad;
            if (want <= WT_NF || w->have[h] == want || ((w->busy >> h) & 1u) || trk[ti].engine != ENGI_WAVE ||
                !wv_user_ok(s))
                continue;
            f = irq_save();
            w->busy |= (uint8_t)(1u << h);
            irq_restore(f);
            bad = wt_grid((int8_t *)comb_buf[ti] + h * WV_HALF, s);
            f = irq_save();
            if (bad) {                               /* (unreadable: SINE, listed damaged) */
                wt_play &= (uint8_t)~(1u << s);
                wt.dmg |= (uint8_t)(1u << s);
            }
            if (!bad && w->want[h] == want) {
                w->have[h] = (uint8_t)want;
                w->sig = wv_sig(comb_buf[ti], wv_whole(w));
            } else
                w->have[h] = w->nf[h] = 0;
            w->busy &= (uint8_t)~(1u << h);
            irq_restore(f);
            return;
        }
}

/* 102 WT_BEGIN: slot, size u32, crc u32 */
static __attribute__((noinline)) uint32_t wt_begin(const uint8_t *a, uint32_t n)
{
    uint32_t s, size, k, best = 0xFFu, held = 0, i;
    wt_dir_t *d;
    if (n != 11u || a[0] >= WT_NSLOT || a[5] > 15u || a[10] > 15u)
        return 1;
    size = ed_bk_r32(a + 1);
    if (size < WT_HDR + 128u || size > WT_HDR + ST_SECTOR || (size - WT_HDR) % 128u)
        return 1;
    if (!flash_ok)
        return 4;
    if (ed_flash_stop())
        return 3;
    if (!(d = wt_dir()))
        return 4;
    s = a[0];
    wt.put = 0;
    for (i = 0; i < WT_NSLOT; i++)
        if (d->sec[i] < WT_NSEC)
            held |= 1u << d->sec[i];
    for (k = 0; k < WT_NSEC; k++)
        if (!((held >> k) & 1u) && (best == 0xFFu || d->ers[k] < d->ers[best]))
            best = k;
    if (best == 0xFFu) {                             /* every sector a table's: this slot's own, rewritten in place */
        if (d->sec[s] >= WT_NSEC)
            return 4;
        best = d->sec[s];
        k = irq_save();
        wt.val &= (uint8_t)~(1u << s);
        wt.dmg |= (uint8_t)(1u << s);
        wt_play &= (uint8_t)~(1u << s);
        irq_restore(k);
    }
    if (st_erase(WT_SEC(best)))
        return 4;
    wt.put = 1; wt.pslot = (uint8_t)s; wt.psec = (uint8_t)best; wt.psize = size; wt.pcrc = ed_bk_r32(a + 6);
    wt.ppos = 0; wt.pusb = usb.resets; wt.pms = fm1_ms;
    return 0;
}
static int wt_live(uint32_t s)                   /* the upload into slot s still open */
{
    if (wt.put && wt.pslot == s && wt.pusb == usb.resets && fm1_ms - wt.pms <= 15000u)
        return 1;
    wt.put = 0;
    return 0;
}
/* 103 WT_DATA: slot, offset u32, pack7 (in order): the header staged, the codes into the sector */
static __attribute__((noinline)) uint32_t wt_data(const uint8_t *a, uint32_t n)
{
    uint8_t *c = WT_PIECE;
    uint32_t cnt, o, k;
    if (n < 7u || a[5] > 15u)
        return 1;
    if (!wt_live(a[0]))
        return 5;
    if (ed_bk_r32(a + 1) != wt.ppos)
        return 1;
    cnt = ed_unpack7(a + 6, n - 6u, c, WT_HDR);
    if (!cnt || cnt > wt.psize - wt.ppos)
        return 1;
    if (ed_flash_stop())
        return 3;
    proj_wire_gen++;
    o = wt.ppos;
    k = o >= WT_HDR ? 0u : WT_HDR - o < cnt ? WT_HDR - o : cnt;
    memcpy(WT_PEND + o, c, k);
    if (cnt > k && st_prog(WT_SEC(wt.psec) + o + k - WT_HDR, c + k, cnt - k)) {
        wt.put = 0;
        return 4;
    }
    wt.ppos += cnt;
    wt.pms = fm1_ms;
    return 0;
}
/* 104 WT_END: slot [, 1 abort]: the record checked end to end (its CRC, the header's own), then the directory */
static __attribute__((noinline)) uint32_t wt_end(const uint8_t *a, uint32_t n, uint32_t *id)
{
    const uint8_t *hd = WT_PEND;
    uint32_t len, c, s;
    wt_dir_t *d;
    *id = 0;
    if (!n || n > 2u || (n == 2u && a[1] > 1u))
        return 1;
    if (!wt_live(a[0]))
        return 5;
    if (n == 2u && a[1]) {                           /* aborted: the slot as it was (rewritten in place: damaged) */
        wt.put = 0;
        return 0;
    }
    if (ed_flash_stop())
        return 3;
    wt.put = 0;
    if (wt.ppos != wt.psize)
        return 1;
    len = wt_hdr_len(hd);
    c = st_crc32_add(0xFFFFFFFFu, hd, WT_HDR);
    if (!len || len != wt.psize - WT_HDR || wt_codes_crc(&c, wt.psec, len) || ~c != wt.pcrc)
        return 2;
    c = st_crc32_add(0xFFFFFFFFu, hd + 32, WT_HDR - 32u);
    if (wt_codes_crc(&c, wt.psec, len) || ~c != wt_rd32(hd + 24))
        return 2;
    if (!(d = wt_dir()))
        return 4;
    s = wt.pslot;
    memcpy(d->hdr[s], hd, WT_HDR);
    d->sec[s] = wt.psec;
    d->gen[s]++;
    d->ers[wt.psec]++;
    if (wt_save(d))
        return 4;
    wt_mark(s, d->hdr[s], d->sec[s]);
    wt_redo(1u << s);
    *id = wt_rd32(hd + 24);
    return 0;
}
/* 105 WT_OP: 0 DELETE slot, 1 RENAME slot + 12 B, 2 MOVE slot, to (the two swapped): the directory only */
static __attribute__((noinline)) uint32_t wt_op(const uint8_t *a, uint32_t n)
{
    uint32_t s, t, i;
    wt_dir_t *d;
    if (n < 2u || a[0] > 2u || a[1] >= WT_NSLOT || (a[0] == 0u && n != 2u) || (a[0] == 1u && n != 14u) ||
        (a[0] == 2u && (n != 3u || a[2] >= WT_NSLOT)))
        return 1;
    for (i = 0; a[0] == 1u && i < 12u; i++)
        if (a[2 + i] < 0x20u || a[2 + i] > 0x7Eu)
            return 1;
    if (!flash_ok)
        return 4;
    if (ed_flash_stop())
        return 3;
    if (!(d = wt_dir()))
        return 4;
    s = a[1];
    t = a[0] == 2u ? a[2] : s;
    if (d->sec[s] >= WT_NSEC && d->sec[t] >= WT_NSEC)
        return 6;
    if (wt.put && (wt.pslot == s || wt.pslot == t))
        wt.put = 0;                                  /* (an upload into either: dropped) */
    if (a[0] == 0u) {
        d->sec[s] = 0xFFu;
        memset(d->hdr[s], 0, WT_HDR);
    } else if (a[0] == 1u)
        memcpy(d->hdr[s] + 12, a + 2, 12);
    else if (s != t) {
        uint16_t g = d->gen[s];
        uint8_t k = d->sec[s];
        for (i = 0; i < WT_HDR; i++) {
            uint8_t x = d->hdr[s][i];
            d->hdr[s][i] = d->hdr[t][i];
            d->hdr[t][i] = x;
        }
        d->sec[s] = d->sec[t]; d->sec[t] = k;
        d->gen[s] = d->gen[t]; d->gen[t] = g;
    }
    if (wt_save(d))
        return 4;
    wt_mark(s, d->hdr[s], d->sec[s]);
    if (t != s)
        wt_mark(t, d->hdr[t], d->sec[t]);
    wt_redo(1u << s | 1u << t);
    return 0;
}
/* 106 WT_GET's piece into WT_PIECE: slot, offset u32, count u14 (1..256), within the header or within the codes */
static __attribute__((noinline)) uint32_t wt_get(const uint8_t *a, uint32_t n)
{
    uint8_t *c = WT_PIECE, h[4];
    uint32_t s = a[0], off = ed_bk_r32(a + 1), cnt = (uint32_t)a[6] | (uint32_t)a[7] << 7, base;
    if (n != 8u || s >= WT_NSLOT || a[5] > 15u || !cnt || cnt > 256u)
        return 1;
    if (!flash_ok)
        return 4;
    if (wt.sec[s] >= WT_NSEC)
        return 6;
    proj_wire_gen++;
    base = st_sector(OBJ_WTDIR, wt.cur) + ST_PAYLOAD_OFF + s * WT_HDR;
    if (off < WT_HDR)
        return off + cnt > WT_HDR ? 1u : st_read(base + off, c, cnt) ? 4u : 0u;
    return st_read(base + 28u, h, 4) ? 4u : off - WT_HDR + cnt > wt_rd32(h) || off - WT_HDR + cnt > ST_SECTOR ? 1u :
           st_read(WT_SEC(wt.sec[s]) + off - WT_HDR, c, cnt) ? 4u : 0u;
}
static __attribute__((noinline)) const wt_dir_t *wt_list_dir(void)   /* WT_LIST's directory (0: unreadable) */
{
    return flash_ok ? wt_dir() : 0;
}
/* 101..106: 1 handled (the reply built). (Only the reply here: the requests' globals in the workers above, so the
 * reply's counter ed_n stays used alone, out of the merged globals the sound's recorded code reaches) */
static __attribute__((noinline)) int ed_wt_handle(uint32_t cmd, const uint8_t *a, uint32_t n)
{
    uint32_t rc, s, i, id;
    if (cmd < ED_WT_LIST || cmd > ED_WT_GET)
        return 0;
    s = n ? a[0] : 127u;
    switch (cmd) {
    case ED_WT_LIST: {                               /* 1, rc, nslot, nsec, free, 25 B a slot */
        const wt_dir_t *d = n ? 0 : wt_list_dir();
        uint32_t fr = WT_NSEC;
        rc = n ? 1u : d ? 0u : 4u;
        for (i = 0; d && i < WT_NSLOT; i++)
            fr -= d->sec[i] < WT_NSEC;
        ed_b(1); ed_b(rc); ed_b(WT_NSLOT); ed_b(WT_NSEC); ed_b(d ? fr : 0u);
        for (s = 0; s < WT_NSLOT; s++) {
            const uint8_t *h = d ? d->hdr[s] : 0;
            uint32_t st = !d || d->sec[s] >= WT_NSEC ? 0u : ((wt.val >> s) & 1u) ? 1u : 2u, g = st ? d->gen[s] : 0u;
            ed_b(st); ed_b(st ? h[5] : 0u); ed_b(st ? h[7] : 0u); ed_b(st ? h[9] : 0u); ed_b(st ? h[8] : 0u);
            ed_b(st ? wt_used(s) : 0u); ed_b(g & 127u); ed_b((g >> 7) & 127u); ed_bk_u32(st ? wt_rd32(h + 24) : 0u);
            for (i = 0; i < 12u; i++)
                ed_b(st ? h[12 + i] : 0u);
        }
        break;
    }
    case ED_WT_BEGIN:
        rc = wt_begin(a, n);
        ed_b(s); ed_b(rc);
        break;
    case ED_WT_DATA:
        rc = wt_data(a, n);
        ed_b(s); ed_b(rc); ed_bk_u32(wt.put ? wt.ppos : 0u);
        break;
    case ED_WT_END:
        rc = wt_end(a, n, &id);
        ed_b(s); ed_b(rc); ed_bk_u32(id);
        break;
    case ED_WT_OP:
        rc = wt_op(a, n);
        ed_b(n ? a[0] : 127u); ed_b(rc);
        break;
    default: {                                       /* WT_GET */
        uint32_t cnt = n == 8u ? (uint32_t)a[6] | (uint32_t)a[7] << 7 : 0u;
        rc = n == 8u ? wt_get(a, n) : 1u;
        ed_b(s); ed_b(rc); ed_bk_u32(n == 8u ? ed_bk_r32(a + 1) : 0u); ed_b(rc ? 0u : cnt & 127u); ed_b(rc ? 0u : cnt >> 7);
        if (!rc)
            ed_bk_pack(WT_PIECE, cnt);
        break;
    }
    }
    return 1;
}

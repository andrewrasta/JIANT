/* SPDX-License-Identifier: GPL-3.0-only
 * Copyright (C) 2026 Juan Ignacio Antonucci (Juan Jiant) */
/* (V10.8.75, the owner: "Lo implementaría solo en math") MATH USER: a formula of one's own on a MATH track, written in
 * the web editor (or JIANT BYTE: the same formulas) and sent with the editor protocol's FORMULA (100). One a track; the
 * track plays it at ALGO USER (stored -4: before B01 / F01, the knob's first detent once the track holds a formula;
 * eng_lofi.c lofi_desc), through MATH's BYTE or FLOAT voice like any of its own formulas: VAR, MOTION, LOOP, BEND, GRIT,
 * CHIP, SYNC as for them.
 *
 * The code is JIANT BYTE's formula machine (fvm.c, GPL-3.0, the owner's): its compiler's instructions, serialized. BYTE
 * compiles a text to fvm_ins_t {op, md, k}; this is the same list, byte for byte its operators' numbers and meaning
 * (FVM_OPS2 / FVM_OPS1, copied below), run a sample at a time here (BYTE runs each instruction over a block). Kept: every
 * stateless instruction (the INT bytebeat ops, the FIX floatbeat ops, sin cos tri saw sqr abs min max floor int fix rnd
 * sat clip, ?:, the string tables); not here (refused when checked): ph() lp() hp() (a state per voice), eu(), FUNC's
 * music calls and func{} programs. The variables: t, w (FLOAT's phase), a (VAR's 1..16, BYTE's voice), n, v (the note,
 * its velocity); any other of BYTE's reads 0, as BYTE's own do where its host does not make them.
 *
 * The bytes (at most MU_MAX), as web/EDITOR_PROTOCOL.md "100 FORMULA" lists them:
 *   [0]        bit 0 the result's type (0 INT: its low byte the sample, as bytebeat; 1 FIX: Q16.16, -1 .. 1 the sample),
 *              bit 1 a table pool follows; the other bits 0
 *   [1], ..    (bit 1) its length (1 .. 32), then its bytes (the formula's strings: "36364689"[t>>11&7])
 *   then each instruction: op | md << 6, op BYTE's FO_ number (0 .. 54), md the right operand (or a push's value):
 *              0 the stack, 1 a number (LEB128: 7 bits a byte, the low first, bit 7 more), 2 a variable (a byte: bit 7
 *              a per-sample one, FA_*, else a per-block one, FU_*), 3 t (FA_T, the commonest: no byte)
 *              TAB (54) a number too, its table (offset << 8 | length) in the pool.
 * Checked once when it arrives (mu_check: every op known, its operand whole, the stack never under 1 nor over MU_DEPTH,
 * one left, the tables inside the pool); the machine (mu_run) also never leaves its stack nor its code whatever the bytes
 * (a set half written as a block reads it): / and % by 0 are 0, a shift's count & 31 (BYTE's). Time: one pass over at
 * most MU_MAX bytes a sample, no loop. */
#define MU_MAX 64u                                      /* bytes of a formula */
#define MU_DEPTH 12u                                    /* its stack (BYTE's FVM_DEPTH) */
#define MU_ALGO (-4)                                    /* ALGO USER, stored (-4 .. -1: USER) */
enum { MO_ADD, MO_SUB, MO_MUL, MO_DIVU, MO_MODU, MO_AND, MO_OR, MO_XOR, MO_SHL, MO_SHR, MO_LTU, MO_LEU, MO_GTU, MO_GEU,
       MO_EQ, MO_NE, MO_LTS, MO_LES, MO_GTS, MO_GES, MO_LAND, MO_LOR, MO_MINU, MO_MAXU, MO_MINS, MO_MAXS, MO_MULF,
       MO_MULIF, MO_DIVF, MO_DIVFI, MO_MODF, MO_EU, MO_NBIN,
       MO_NEG, MO_NOT, MO_LNOT, MO_ITOF, MO_FTOI, MO_ABS, MO_FLOOR, MO_SINI, MO_SINF, MO_TRII, MO_TRIF, MO_SAWI, MO_SAWF,
       MO_SQRI, MO_SQRF, MO_RNDI, MO_RNDF, MO_SAT, MO_NUN,
       MO_PUSH, MO_SEL, MO_TAB };                       /* (BYTE's FO_*, the same numbers: tests/math_user_test.c) */
static struct { uint8_t c[NTRK][1u + MU_MAX], pad[4]; } mu_cs;   /* each track's formula: [0] its length (0: none), its
                                                         * bytes (pad: a number read past a half-written last one) */
#define mu_c (mu_cs.c)
typedef struct { const uint8_t *c; uint32_t u[3], k, r; uint8_t ok, n, need, pad; } mu_cx_t;   /* (32 B: an index a shift) */
static mu_cx_t mu_x[2];                                 /* each core's voice: its code, a n v, BYTE's last t and value */

static __attribute__((noinline)) uint32_t mu_hash(uint32_t h)                     /* (BYTE's fvm_hash: rnd) */
{
    h *= 0x9E3779B1u;
    h ^= h >> 15;
    h *= 0x85EBCA77u;
    return h ^ (h >> 13);
}
static uint32_t mu_divf(int32_t a, int32_t b)           /* (a << 16) / b truncated, its low 32 bits (BYTE's int64 DIVF;
                                                         * no 64-bit division in the image): the divider for the top, the
                                                         * low 16 bits by one more division (b < 2^16) or 16 steps */
{
    uint32_t n = a < 0 ? 0u - (uint32_t)a : (uint32_t)a, d = b < 0 ? 0u - (uint32_t)b : (uint32_t)b, q = n / d, r = n % d, i;
    if (d < 65536u)
        q = (q << 16) + (r << 16) / d;
    else
        for (i = 0; i < 16u; i++) {                     /* (r < d <= 2^31: r << 1 stays in 32 bits) */
            r <<= 1;
            q = q << 1 | (r >= d);
            if (r >= d) r -= d;
        }
    return (a ^ b) < 0 ? 0u - q : q;
}
#define I32(v) ((int32_t)(v))
#define U32(v) ((uint32_t)(v))
/* BYTE's FVM_OPS2 and FVM_OPS1 (fvm.c), a and b in, the result out (the same values; written for the flash: the
 * comparisons and min / max folded, a 64-bit product through core.h's helper) */
static __attribute__((noinline)) uint32_t mu_op(uint32_t o, uint32_t a, uint32_t b)
{
    uint32_t k;
    if (o - MO_LTU < 10u) {                             /* LTU LEU GTU GEU EQ NE LTS LES GTS GES */
        if (o >= MO_LTS)                                /* (signed: the sign bit flipped, then unsigned) */
            a ^= 0x80000000u, b ^= 0x80000000u, o -= 6u;
        else if (o >= MO_EQ)
            return (a == b) ^ (o & 1u);
        if (o >= MO_GTU)                                /* (a > b: b < a) */
            k = a, a = b, b = k, o -= 2u;
        return o == MO_LTU ? a < b : a <= b;
    }
    if (o - MO_MINU < 4u)                               /* MINU MAXU MINS MAXS */
        return ((o >= MO_MINS ? I32(a) < I32(b) : a < b) ^ (o & 1u)) ? a : b;
    if (o - MO_SINI < 2u) {                             /* SINI SINF: a byte (256 a turn) or Q16 (a turn) */
        k = (uint32_t)sine_i(o == MO_SINI ? a << 24 : a << 16);
        return o == MO_SINI ? (k + 32768u) >> 8 : k * 2u;
    }
    if (o - MO_RNDI < 2u) {                             /* RNDI RNDF */
        k = mu_hash(a);
        return o == MO_RNDI ? k : U32(I32(k) >> 15);
    }
    switch (o) {
    case MO_ADD: return a + b;
    case MO_SUB: return a - b;
    case MO_MUL: case MO_MULIF: return a * b;           /* (MULIF: (int64) a * b's low 32 bits) */
    case MO_DIVU: return b ? a / b : 0u;
    case MO_MODU: return b ? a % b : 0u;
    case MO_AND: return a & b;
    case MO_OR: return a | b;
    case MO_XOR: return a ^ b;
    case MO_SHL: return a << (b & 31u);
    case MO_SHR: return a >> (b & 31u);
    case MO_LAND: return a && b;
    case MO_LOR: return a || b;
    case MO_MULF: return U32(I32(mul64(I32(a), I32(b)) >> 16));
    case MO_DIVF: return I32(b) ? mu_divf(I32(a), I32(b)) : 0u;
    case MO_DIVFI: return (I32(b) && I32(b) != -1) ? U32(I32(a) / I32(b)) : (I32(b) ? U32(-I32(a)) : 0u);
    case MO_MODF: return (I32(b) && I32(b) != -1) ? U32(I32(a) % I32(b)) : 0u;
    case MO_NEG: return U32(-I32(a));
    case MO_NOT: return ~a;
    case MO_LNOT: return !a;
    case MO_ITOF: return a << 16;
    case MO_FTOI: return U32(I32(a) >> 16);
    case MO_ABS: return I32(a) < 0 ? U32(-I32(a)) : a;
    case MO_FLOOR: return a & 0xFFFF0000u;
    case MO_TRII: return (a & 128u) ? 255u - ((a & 127u) << 1) : (a & 127u) << 1;
    case MO_TRIF: return (a & 0x8000u) ? U32(196608 - 4 * I32(a & 0xFFFFu)) : U32(4 * I32(a & 0xFFFFu) - 65536);
    case MO_SAWI: return a & 255u;
    case MO_SAWF: return U32(2 * I32(a & 0xFFFFu) - 65536);
    case MO_SQRI: return (a & 128u) ? 0u : 255u;
    case MO_SQRF: return (a & 0x8000u) ? U32(-65536) : 65536u;
    case MO_SAT: return U32(softclip(I32(a) >> 1) * 2);
    }
    return 0u;
}
#undef I32
#undef U32
/* the formula c (mu_c's: its length first) at t, w; u: a n v. Its stack is 16 deep and indexed & 15, its code read up
 * to its length: whatever the bytes, it stays inside both */
static __attribute__((noinline)) uint32_t mu_run(const uint8_t *c, uint32_t t, uint32_t w, const uint32_t *u)
{
    uint32_t s[16], sp = 0, n = c[0] > MU_MAX ? MU_MAX : c[0], np = 0;
    const uint8_t *p = c + 2, *e = c + 1 + n;
    s[0] = 0;
    if (n && (c[1] & 2u))
        np = c[2] & 31u, p = c + 3 + np;
    while (p < e) {
        uint32_t o = *p++, md = o >> 6, b = 0, k, sh;
        o &= 63u;
        if (md == 1u || o == MO_TAB)                    /* a number */
            for (sh = 0; sh < 32u; sh += 7u) {
                k = *p++;
                b |= (k & 127u) << sh;
                if (!(k & 128u))
                    break;
            }
        else if (md == 2u) {                            /* a variable */
            k = *p++;
            b = k == 128u ? t : k == 129u ? w : k == 0u ? u[0] : k == 8u ? u[1] : k == 9u ? u[2] : 0u;
        } else if (md == 3u)
            b = t;
        else if (o < MO_NBIN)
            b = s[--sp & 15u];
        if (o == MO_PUSH) {
            s[sp++ & 15u] = b;
            continue;
        }
        if (o == MO_SEL) {                              /* c ? x : y */
            sp -= 2u;
            k = s[sp & 15u];
            s[(sp - 1u) & 15u] = s[(sp - 1u) & 15u] ? k : s[(sp + 1u) & 15u];
        } else if (o == MO_TAB) {                       /* a string: its byte at the index, modulo its length */
            k = b & 255u;
            s[(sp - 1u) & 15u] = k ? c[3u + (((b >> 8) + s[(sp - 1u) & 15u] % k) & 31u)] : 0u;
        } else
            s[(sp - 1u) & 15u] = mu_op(o, s[(sp - 1u) & 15u], b);
    }
    return s[0];
}
/* (eng_lofi.c lofi_render, each voice's block) this core's voice: its track's code, its note and velocity, and how
 * often the formula may be read: at most 11025 times a second, every rate (VH_SH: 44.1, 22.05, 11 kHz) and
 * hold (BYTE's GRIT and 4B/2: a call each held sample) alike; between, the value read last */
#define MU_VOICES 4u                                    /* (voice.c mu_cap) voices sounding a formula of one's own */
static __attribute__((noinline)) void mu_voice(const track_t *t, const voice_t *v)
{
    mu_cx_t *x = &mu_x[MC_CPU() & 1u];
    const int16_t *p = t->p;
    uint32_t vsh = VH_SH(), h = 1u;
    x->c = mu_c[(uint32_t)(t - trk) % NTRK];
    x->u[0] = 0;
    x->u[1] = v->note;
    x->u[2] = v->vel;
    x->ok = 0;
    if (p[P_E1] != RW_FLOAT)                            /* (lofi_byte_render's hold, at this rate: a call each) */
        h = ((1u + (p[P_E0] == CHIP_4B2)) * (1u + ((uint32_t)p[P_E5] >> 3)) + vsh) >> vsh;
    h = (h + !h) << vsh;                                /* (44.1 kHz samples a call) */
    x->need = (uint8_t)(h >= 4u ? 1u : h == 1u ? 4u : 2u);   /* (calls a read: 4 samples at 44.1 kHz at least) */
    x->n = (uint8_t)(x->need * 2u);                     /* (a bucket: a call adds one, a read takes need; t a little
                                                         * uneven under the cap is read as it comes) */
}
/* BYTE's voice (lofi_byte, ALGO USER): the formula at t with VAR's a; a t the block already read, its value again (t
 * moves at ~8 kHz at C4); a new t read only once the cap allows */
static __attribute__((noinline)) uint32_t mu_byte(uint32_t t, uint32_t a)
{
    mu_cx_t *x = &mu_x[MC_CPU() & 1u];
    if (x->n < x->need * 2u)
        x->n++;
    if (x->ok && (x->k == t || x->n < x->need))         /* (the same t, or past the cap: the value read last) */
        return x->r;
    if (x->ok)
        x->n = (uint8_t)(x->n - x->need);
    x->u[0] = a;
    x->r = mu_run(x->c, t, 0u, x->u);
    x->k = t;
    x->ok = 1;
    return x->r;
}
/* FLOAT's voice (lofi_float, ALGO USER): t and the note's phase (x: MATH's, Q8 t; BYTE's w is x << 3, Q16 turns); the
 * sample by the result's type (BYTE's fvm_sample), read at most as the cap allows (held between) */
static __attribute__((noinline)) int32_t mu_float(uint32_t t, uint32_t x)
{
    mu_cx_t *m = &mu_x[MC_CPU() & 1u];
    uint32_t v;
    int32_t s;
    if (m->n < m->need * 2u)
        m->n++;
    if (m->ok && m->n < m->need)
        return (int32_t)m->r;
    if (m->ok)
        m->n = (uint8_t)(m->n - m->need);
    m->ok = 1;
    v = mu_run(m->c, t, x << 3, m->u);
    if (!(m->c[1] & 1u))
        s = (int32_t)(v & 255u) * 256 - 32640;
    else {
        s = (int32_t)v >> 1;
        s = s > 32767 ? 32767 : s < -32767 ? -32767 : s;
    }
    m->r = (uint32_t)s;
    return s;
}

/* ---- the main loop's: a formula checked, set, read */
/* (V10.8.75) MATH's ALGO stored as a biased byte (projects, user presets: the value + 64): 128 .. 191 (B33 .. B48,
 * F33 .. F48) come back as -128 .. -65; e's values p as stored, their ALGO as it was (USER, -4 .. -1, as stored) */
static __attribute__((noinline)) void mu_algo_in(uint32_t e, int16_t *p)
{
    if (e == ENGI_LOFI && p[P_E2] < -64)
        p[P_E2] = (int16_t)(p[P_E2] + 256);
}
/* 1: n bytes at c are a formula this machine runs (as above) */
static int mu_check(const uint8_t *c, uint32_t n)
{
    uint32_t i = 1, sp = 0, np = 0;
    if (!n || n > MU_MAX || c[0] > 3u)
        return 0;
    if (c[0] & 2u) {
        np = n > 1u ? c[1] : 0u;
        if (!np || np > 32u)
            return 0;
        i = 2u + np;
    }
    if (i >= n)
        return 0;
    while (i < n) {
        uint32_t o = c[i++], md = o >> 6, b = 0, k, sh;
        o &= 63u;
        if (md == 1u || o == MO_TAB) {
            for (sh = 0;; sh += 7u) {
                if (i >= n || sh > 28u)
                    return 0;
                k = c[i++];
                b |= (k & 127u) << sh;
                if (!(k & 128u))
                    break;
            }
        } else if (md == 2u && i++ >= n)
            return 0;
        if (o == MO_PUSH) {
            if (!md)
                return 0;
            sp++;
        } else if (o < MO_NBIN && o != MO_EU) {         /* (md 0: its operand popped) */
            if (sp < 1u + !md)
                return 0;
            sp -= !md;
        } else if (o > MO_NBIN && o < MO_NUN) {
            if (md || !sp)
                return 0;
        } else if (o == MO_SEL) {
            if (md || sp < 3u)
                return 0;
            sp -= 2u;
        } else if (o != MO_TAB || md || !sp || !(b & 255u) || (b >> 8) + (b & 255u) > np)
            return 0;
        if (sp > MU_DEPTH)
            return 0;
    }
    return sp == 1u;
}
/* track tr's formula: n bytes of c (0: none). 1: refused (the track's as it was) */
static int mu_set(uint32_t tr, const uint8_t *c, uint32_t n)
{
    volatile uint8_t *d = mu_c[tr % NTRK];
    if (n && !mu_check(c, n))
        return 1;
    d[0] = 0;                                           /* (a block reading it meanwhile: none, or the new one whole) */
    memcpy((uint8_t *)d + 1, c, n);
    d[0] = (uint8_t)n;
    return 0;
}

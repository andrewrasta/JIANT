// Copyright (C) 2026 Juan Ignacio Antonucci (Juan Jiant). All rights reserved.
/* (V10.7.69, the owner) MATH FLOAT's MORPH between ALGO A and ALGO B (where CHIP was; MORPH where BEND was): MORPH 0
 * A alone, bit for bit as before; MORPH 127 B alone (as ALGO B on its own); between, neither.
 * (byte-morph, the owner: "Math ya tiene morph entre fórmulas de float ... hacerlo también en byte") and BYTE's (and
 * SYNC's): ALGO B and MORPH on MATH's MORE page (KNOB 3, 4: core.h P_MALGB, P_MMRPH: EDIT > MORPH's slot),
 * through lofi_render at half rate (the voice's own set-up: TIME, USER):
 *   MORPH 0     A alone, bit for bit as before (the hashes of b983fbb3, V10.8.77: with VAR, BEND, LOOP, ALGO 128 ..
 *               191, WAVE SYNC), whatever ALGO B holds
 *   MORPH 127   B alone, as ALGO = B (its own start, BYTE_T0; with VAR BEND LOOP; SYNC too)
 *   between     neither; B from its own start (lofi_bsel packs B's start less A's); USER as A morphs as its bytecode's
 *               formula does
 *   a factory sound, a store of before: MORPH 0; the knobs on BYTE's MORE (none on FLOAT's); a track of zeros: A
 * Built and run by CI (voice-user-check.yml) */
#define UI_TEST_NO_MAIN 1
#include "ui_test.c"
#include "math_user_gold.h"

static uint32_t take(uint32_t a, uint32_t b, int16_t mo)   /* FLOAT, ALGO a, ALGO B b, MORPH mo, a fresh voice at C4's
                                                         * rate, the engine's render alone: its hash */
{
    static track_t t;
    static voice_t v;
    static int32_t o[CTL];
    vmod_t m;
    tsvf_t flt;
    uint32_t k, i, h = 2166136261u;
    memset(&t, 0, sizeof t); memset(&v, 0, sizeof v); memset(&m, 0, sizeof m);
    t.p[P_E1] = RW_FLOAT; t.p[P_E2] = (int16_t)(a * 4u); t.p[P_E0] = (int16_t)(b * 4u); t.p[P_E6] = mo;
    t.p[P_FCUT] = 127; t.p[P_FRES] = 50;
    m.amp0 = m.amp1 = 32767; m.shape = 64 << 8;
    tsvf_coef(&flt, 127 << 8, 50);
    lofi_note_on(&t, &v);
    for (k = 0; k < 100u; k++) {
        memset(o, 0, sizeof o);
        lofi_float_render(&t, &v, o, CTL, &m, pitch_inc(60 << 4), &flt);
        for (i = 0; i < CTL; i++) h = (h ^ (uint32_t)o[i]) * 16777619u;
    }
    return h;
}

/* BYTE (WAVE w: 5 BYTE, 7 SYNC), ALGO a (its stored value: formula a / 4; MU_ALGO USER), ALGO B stored bs (formula
 * bs * 3 / 8), MORPH ms, VAR var, BEND bend, LOOP loop, at note n, TIME LOCK, half rate, 300 blocks
 * through lofi_render: the output's hash */
static uint32_t bhash(int16_t w, int16_t a, int16_t bs, int16_t ms, int16_t var, int16_t bend, int16_t loop, uint32_t n)
{
    static voice_t v;
    static int32_t o[CTL];
    vmod_t m;
    track_t *t = &trk[0];
    uint32_t k, i, h = 2166136261u;
    memset(&v, 0, sizeof v); memset(&m, 0, sizeof m);
    t->eng_req = t->engine = ENGI_LOFI;
    t->p[P_E0] = 2; t->p[P_E1] = w; t->p[P_E2] = a; t->p[P_E3] = var; t->p[P_E4] = 0;
    t->p[P_E5] = 0; t->p[P_E6] = bend; t->p[P_E7] = loop; t->p[P_FCUT] = 127; t->p[P_FRES] = 50;
    t->p[P_MTIME] = MT_LOCK;
    t->p[P_MALGB] = bs; t->p[P_MMRPH] = ms;
    m.amp0 = m.amp1 = 32767; m.shape = 64 << 8; m.pitch16 = (int32_t)n << 4;
    vh_sh_c[0] = 1;
    lofi_note_on(t, &v);
    v.note = (uint8_t)n; v.vel = 100;
    for (k = 0; k < 300u; k++) {
        memset(o, 0, sizeof o);
        lofi_render(t, &v, o, CTL / 2u, &m);
        for (i = 0; i < CTL / 2u; i++) h = (h ^ (uint32_t)o[i]) * 16777619u;
    }
    vh_sh_c[0] = 0;
    return h;
}
static uint32_t bsel2(const int16_t *p, uint32_t *t0)  /* lofi_bsel: f, *t0 its start */
{
    uint64_t r = lofi_bsel(p);
    *t0 = (uint32_t)(r >> 32);
    return (uint32_t)r;
}
#define BS(f) ((int16_t)(((f) * 8 + 2) / 3))            /* ALGO B's stored value for formula f (0 .. 47: B01 .. B48) */
#define M(x) ((int16_t)(x))                             /* MORPH x */

static int byte_morph(void)
{
    int bad = 0;
    char val[8];
    const char *u;
    uint32_t f, ok = 1, ab, a0, b0, mid;
    for (f = 0; f < 48u; f++)                           /* (ALGO B's stored value and its name: one formula) */
        ok &= (uint32_t)BS(f) * 3u >> 3 == f;
    bad += check("MATH BYTE ALGO B: 0 .. 127 over B01 .. B48, a detent each (the render's formula its name's)", ok);
    /* MORPH 0: as V10.8.77 (b983fbb3's hashes, the same set-up), whatever ALGO B is */
    bad += check("MATH BYTE MORPH 0: ALGO A alone, bit for bit as before (B02 at C4)",
                 bhash(5, 4, BS(7), M(0), 0, 0, 0, 60) == 0x31976fa8u && bhash(5, 4, 0, M(0), 0, 0, 0, 60) == 0x31976fa8u);
    bad += check("MATH BYTE MORPH 0: as before with VAR and BEND (G4), LOOP (C3), ALGO 150 with VAR (C5), WAVE SYNC",
                 bhash(5, 4, BS(20), M(0), 40, 70, 0, 67) == 0xf0f5a578u && bhash(5, 64, BS(3), M(0), 0, 0, 80, 48) == 0x82606d27u &&
                 bhash(5, 150, BS(40), M(0), 20, 0, 0, 72) == 0xa80b1e6fu && bhash(7, 4, BS(9), M(0), 0, 0, 0, 60) == 0x31976fa8u);
    /* MORPH 127: B alone, as ALGO = B (B08: a start of its own, 31 x 512 t) */
    bad += check("MATH BYTE MORPH 127: ALGO B alone, as ALGO = B (its own start)",
                 bhash(5, 4, BS(7), M(127), 0, 0, 0, 60) == bhash(5, 28, BS(0), M(0), 0, 0, 0, 60));
    bad += check("MATH BYTE MORPH 127: with VAR BEND LOOP, B33 (ALGO 128 ..), WAVE SYNC: B alone each",
                 bhash(5, 4, BS(13), M(127), 40, 70, 30, 67) == bhash(5, 52, BS(0), M(0), 40, 70, 30, 67) &&
                 bhash(5, 4, BS(32), M(127), 0, 0, 0, 72) == bhash(5, 128, BS(0), M(0), 0, 0, 0, 72) &&
                 bhash(7, 4, BS(7), M(127), 0, 0, 0, 60) == bhash(7, 28, BS(0), M(0), 0, 0, 0, 60));
    a0 = bhash(5, 4, BS(7), M(0), 0, 0, 0, 60);
    b0 = bhash(5, 28, BS(0), M(0), 0, 0, 0, 60);
    mid = bhash(5, 4, BS(7), M(64), 0, 0, 0, 60);
    ab = bhash(5, 4, BS(7), M(1), 0, 0, 0, 60);
    bad += check("MATH BYTE MORPH 1, 64: between, neither A nor B; 64 not 1", mid != a0 && mid != b0 && ab != a0 && ab != mid);
    {   /* lofi_bsel: the block's formula, its start, B's start less A's */
        int16_t p[P_COUNT];
        uint32_t t0, g;
        memset(p, 0, sizeof p);
        p[P_E2] = 4; p[P_MALGB] = BS(7); p[P_MMRPH] = M(0);
        g = bsel2(p, &t0);
        ok = g == 1u && t0 == 0u;
        p[P_MMRPH] = M(127);
        g = bsel2(p, &t0);
        ok &= g == 7u && t0 == 31u << 9;
        p[P_MMRPH] = M(64);
        g = bsel2(p, &t0);
        ok &= (g & 63u) == 62u && (g >> 6 & 63u) == 1u && (g >> 12 & 63u) == 7u && (g >> 18 & 127u) == 64u &&
              ((int32_t)g >> 26) == 31 && t0 == 0u;
        p[P_E2] = 28; p[P_MALGB] = BS(0);               /* (B08 to B01: B's start before A's) */
        g = bsel2(p, &t0);
        ok &= ((int32_t)g >> 26) == -31 && t0 == 31u << 9;
        p[P_E2] = MU_ALGO;                              /* (USER: its start 0, its formula 63) */
        g = bsel2(p, &t0);
        ok &= (g >> 6 & 63u) == 63u && ((int32_t)g >> 26) == 0 && t0 == 0u;
        bad += check("MATH BYTE MORPH between: A, B, MORPH and B's own start (less A's) packed once a block", ok);
    }
    {   /* USER as A: its bytecode (B01's) morphs as B01 does (at C4, under the 11 kHz cap: B01 bit for bit) */
        const mu_gold_t *b01 = &MU_GOLD[0];
        memset(mu_c, 0, sizeof mu_c);
        mu_set(0, b01->code, b01->n);
        bad += check("MATH BYTE USER as ALGO A: MORPH 0, 64, 127 as B01's own (B05 as B)",
                     bhash(5, MU_ALGO, BS(4), M(0), 0, 0, 0, 60) == bhash(5, 0, BS(4), M(0), 0, 0, 0, 60) &&
                     bhash(5, MU_ALGO, BS(4), M(64), 0, 0, 0, 60) == bhash(5, 0, BS(4), M(64), 0, 0, 0, 60) &&
                     bhash(5, MU_ALGO, BS(4), M(127), 0, 0, 0, 60) == bhash(5, 16, BS(0), M(0), 0, 0, 0, 60));
        memset(mu_c, 0, sizeof mu_c);
    }
    /* a factory sound, a store of before: MORPH 0; the knobs on BYTE's MORE page, none on FLOAT's */
    ui_power_on();
    set_engine_of(&trk[0], ENGI_LOFI);
    bad += check("MATH: a factory sound's MORPH 0 (TP's default, every store of before)",
                 trk[0].p[P_MMRPH] == 0 && TP[P_MMRPH].def == 0 && param_store_def(ENGI_LOFI, P_MMRPH) == 0);
    trk[0].p[P_E1] = RW_BYTE;
    param_format(track_desc(&trk[0], P_MMRPH), trk[0].p[P_MMRPH], val, &u);
    ok = str_eq(track_desc(&trk[0], P_MALGB)->label, "ALGO B") && str_eq(track_desc(&trk[0], P_MMRPH)->label, "MORPH") &&
         str_eq(val, "0") && param_turn(track_desc(&trk[0], P_MMRPH), 0, 1) == 1;
    param_format(track_desc(&trk[0], P_MALGB), BS(7), val, &u);
    ok &= str_eq(val, "B08");
    trk[0].p[P_E1] = RW_FLOAT;
    ok &= str_eq(track_desc(&trk[0], P_MALGB)->label, "-") && str_eq(track_desc(&trk[0], P_MMRPH)->label, "-");
    ok &= ev_id_ok(&trk[0], P_MMRPH) == 0;              /* (FLOAT: no MORPH record of this slot) */
    trk[0].p[P_E1] = RW_BYTE;
    ok &= ev_id_ok(&trk[0], P_MMRPH) != 0;              /* (BYTE: MORPH a record's, as EDIT > MORPH's) */
    set_engine_of(&trk[0], ENGI_WHEEL);
    ok &= str_eq(track_desc(&trk[0], P_WRDEP)->label, "DEPTH");
    set_engine_of(&trk[0], ENGI_ANALOG);
    ok &= str_eq(track_desc(&trk[0], P_MORPH)->label, "MORPH") && track_desc(&trk[0], P_MORPH)->max == 127;
    bad += check("MATH: ALGO B, MORPH (0 %, a knob right 1, a record's) on BYTE's MORE; none on FLOAT's; WHEEL ANALOG as before", ok);
    {                                                   /* (a track of zeros, as tests build them: A alone) */
        int16_t z[P_COUNT];
        uint32_t t0;
        memset(z, 0, sizeof z);
        z[P_E2] = 28;
        ok = bsel2(z, &t0) == 7u && t0 == 31u << 9;
    }
    bad += check("MATH: a track of zeros plays ALGO A alone (MORPH 0)", ok);
    return bad;
}

int main(void)
{
    int bad = 0;
    uint32_t a0 = take(7, 28, 0), a1 = take(7, 0, 0), b0 = take(28, 7, 0), b1 = take(7, 28, 127), m = take(7, 28, 64);
    bad += check("MATH FLOAT MORPH 0: ALGO A alone (ALGO B no matter)", a0 == a1);
    bad += check("MATH FLOAT MORPH 127: ALGO B alone (as ALGO = B)", b1 == b0);
    bad += check("MATH FLOAT MORPH 64: between, neither A nor B", m != a0 && m != b0);
    bad += byte_morph();
    printf(bad ? "math-morph: %d FAILED\n" : "math-morph: all ok\n", bad);
    return bad != 0;
}

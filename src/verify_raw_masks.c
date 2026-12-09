/*
 * Independent zero-symmetry-trust, zero-float exact integer verifier for:
 *   Theorem 1: m_perp(S^3) <= 27/40 = 0.675 via F_4 (24 rays, 24 bases) + R_12 (24 rays, 36 bases)
 *   Theorem 3: m_perp(S^3) <= 49/72         via F_4 (24 rays, 24 bases) + R_6  (12 rays,  9 bases)
 *
 * Enumerates ALL 2^24 = 16,777,216 subsets of F_4 (filtering 5,808,671 admissible subsets)
 * and ALL 729 * 4,096 = 2,985,984 raw admissible pairs (M1, M2) in A_6 x P_12 of R_12
 * and ALL 27 * 64 = 1,728 raw admissible pairs (M1, M2) in A_3 x P_6 of R_6,
 * using ONLY 64-bit integer arithmetic with ZERO floating-point operations and ZERO symmetry trust.
 *
 * Compile: gcc -O2 -Wall -Wextra -Werror -o verify_raw_masks verify_raw_masks.c
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>

/* 24 canonical integer rays of Peres / F_4 root system (sorted lexicographically) */
static const int F4_RAYS[24][4] = {
    {0, 0, 0, 1}, {0, 0, 1, -1}, {0, 0, 1, 0}, {0, 0, 1, 1},
    {0, 1, -1, 0}, {0, 1, 0, -1}, {0, 1, 0, 0}, {0, 1, 0, 1},
    {0, 1, 1, 0}, {1, -1, -1, -1}, {1, -1, -1, 1}, {1, -1, 0, 0},
    {1, -1, 1, -1}, {1, -1, 1, 1}, {1, 0, -1, 0}, {1, 0, 0, -1},
    {1, 0, 0, 0}, {1, 0, 0, 1}, {1, 0, 1, 0}, {1, 1, -1, -1},
    {1, 1, -1, 1}, {1, 1, 0, 0}, {1, 1, 1, -1}, {1, 1, 1, 1}
};

static int dot4(int i, int j) {
    return F4_RAYS[i][0]*F4_RAYS[j][0] + F4_RAYS[i][1]*F4_RAYS[j][1]
         + F4_RAYS[i][2]*F4_RAYS[j][2] + F4_RAYS[i][3]*F4_RAYS[j][3];
}

static int norm4(int i) { return dot4(i, i); }

/* Canonical D_4-type (0..5) of a 4-bit mask on an ordered 45-degree 4-ray circle (0, 45, 90, 135 deg) */
static const int C4_LUT[16] = {
    0, 1, 1, 2, 1, 3, 2, 4,
    1, 2, 3, 4, 2, 4, 4, 5
};

/* 11-term exact integer weights (scaled by 480):
 *   S8 weights = 2 * A_INT(u, v), symmetric in (u, v)
 *   T6 weights = B_INT(p, q),     symmetric in (p, q)
 */
static const int S8_MAT[6][6] = {
    { 0,  0,  6,  0,  0, -2},
    { 0,  0,  4,  0, -2, -2},
    { 6,  4,  2,  2,  0, -2},
    { 0,  0,  2,  0,  0,  0},
    { 0, -2,  0,  0,  0,  0},
    {-2, -2, -2,  0,  0,  0}
};

static const int T6_MAT[4][4] = {
    { 0,  0,  4,  0},
    { 0,  0,  2,  0},
    { 4,  2, -5,  0},
    { 0,  0,  0,  0}
};

/* Pure T_6 weights for Theorem 3 (F_4 + R_6 <= 49/72, scaled by 144): */
static const int T6_THM3[4][4] = {
    { 0,  0,  1,  0},
    { 0,  0,  1,  0},
    { 1,  1, -1,  0},
    { 0,  0,  0,  0}
};

static int popcount32(uint32_t x) {
    int c = 0;
    while (x) { x &= (x - 1); c++; }
    return c;
}

int main(void) {
    /* 1. Discover all 24 orthonormal bases of F_4 directly from dot products */
    uint32_t bases[32];
    int n_bases = 0;
    for (int i = 0; i < 24; i++)
      for (int j = i+1; j < 24; j++) if (dot4(i, j) == 0)
        for (int k = j+1; k < 24; k++) if (dot4(i, k) == 0 && dot4(j, k) == 0)
          for (int l = k+1; l < 24; l++) if (dot4(i, l) == 0 && dot4(j, l) == 0 && dot4(k, l) == 0)
            bases[n_bases++] = (1u<<i) | (1u<<j) | (1u<<k) | (1u<<l);
    if (n_bases != 24) { fprintf(stderr, "Expected 24 bases, got %d\n", n_bases); return 1; }

    /* 2. Discover all 9 copies of S_8 = R_4 perp R_4 directly from exact Gram matrices!
     * An ordered 4-tuple (a0, a1, a2, a3) is a cyclic 45-deg R_4 iff:
     *   a0 perp a2, a1 perp a3, and all 4 adjacent pairs have squared cosine 1/2 (2*dot^2 == norm_i * norm_j).
     */
    int r4_list[64][4];
    int n_r4 = 0;
    for (int a0 = 0; a0 < 24; a0++) {
      for (int a2 = a0+1; a2 < 24; a2++) {
        if (dot4(a0, a2) != 0) continue;
        for (int a1 = a0+1; a1 < 24; a1++) {
          if (a1 == a2) continue;
          if (2*dot4(a0,a1)*dot4(a0,a1) != norm4(a0)*norm4(a1)) continue;
          if (2*dot4(a2,a1)*dot4(a2,a1) != norm4(a2)*norm4(a1)) continue;
          for (int a3 = a1+1; a3 < 24; a3++) {
            if (a3 == a2 || dot4(a1, a3) != 0) continue;
            if (2*dot4(a0,a3)*dot4(a0,a3) != norm4(a0)*norm4(a3)) continue;
            if (2*dot4(a2,a3)*dot4(a2,a3) != norm4(a2)*norm4(a3)) continue;
            /* Check coplanarity: 4 rays in R^4 with cyclic 45-deg angles already lie in span(a0, a2)
             * iff (a1.a0)^2/(|a1|^2|a0|^2) + (a1.a2)^2/(|a1|^2|a2|^2) = 1/2 + 1/2 = 1 (automatic!). */
            r4_list[n_r4][0] = a0; r4_list[n_r4][1] = a1;
            r4_list[n_r4][2] = a2; r4_list[n_r4][3] = a3;
            n_r4++;
          }
        }
      }
    }
    if (n_r4 != 18) { fprintf(stderr, "Expected 18 R_4 circles, got %d\n", n_r4); return 1; }

    int s8_list[16][2][4];
    int n_s8 = 0;
    for (int i = 0; i < n_r4; i++) {
      for (int j = i+1; j < n_r4; j++) {
        int all_orth = 1;
        for (int u = 0; u < 4 && all_orth; u++)
          for (int v = 0; v < 4 && all_orth; v++)
            if (dot4(r4_list[i][u], r4_list[j][v]) != 0) all_orth = 0;
        if (all_orth) {
          for (int u = 0; u < 4; u++) {
            s8_list[n_s8][0][u] = r4_list[i][u];
            s8_list[n_s8][1][u] = r4_list[j][u];
          }
          n_s8++;
        }
      }
    }
    if (n_s8 != 9) { fprintf(stderr, "Expected 9 S_8 copies, got %d\n", n_s8); return 1; }

    /* 3. Discover all 16 copies of T_6 = T_3(60) perp T_3(60) directly from exact Gram matrices!
     * A 3-tuple (a0, a1, a2) is a coplanar 60-deg T_3 iff:
     *   all 3 pairwise squared cosines equal 1/4 (4*dot^2 == norm_i * norm_j)
     *   AND the signed triple product dot(a0,a1)*dot(a1,a2)*dot(a2,a0) has the coplanar sign
     *   (Wait: for 3 unit vectors with pairwise cos^2 = 1/4, Gram det = 1 - 3*(1/4) + 2*tau = 1/4 + 2*tau = 0
     *    iff tau = -1/8, i.e., signed product dot(a0,a1)*dot(a1,a2)*dot(a2,a0) < 0!)
     */
    int t3_list[64][3];
    int n_t3 = 0;
    for (int a0 = 0; a0 < 24; a0++) {
      for (int a1 = a0+1; a1 < 24; a1++) {
        int d01 = dot4(a0, a1);
        if (4*d01*d01 != norm4(a0)*norm4(a1)) continue;
        for (int a2 = a1+1; a2 < 24; a2++) {
          int d02 = dot4(a0, a2), d12 = dot4(a1, a2);
          if (4*d02*d02 != norm4(a0)*norm4(a2)) continue;
          if (4*d12*d12 != norm4(a1)*norm4(a2)) continue;
          /* Coplanar iff d01 * d02 * d12 < 0 (Gram det = 1 - 3/4 + 2*(-1/8) = 0!) */
          if ((int64_t)d01 * d02 * d12 < 0) {
            t3_list[n_t3][0] = a0; t3_list[n_t3][1] = a1; t3_list[n_t3][2] = a2;
            n_t3++;
          }
        }
      }
    }
    if (n_t3 != 32) { fprintf(stderr, "Expected 32 coplanar T_3 triples, got %d\n", n_t3); return 1; }

    int t6_list[32][2][3];
    int n_t6 = 0;
    for (int i = 0; i < n_t3; i++) {
      for (int j = i+1; j < n_t3; j++) {
        int all_orth = 1;
        for (int u = 0; u < 3 && all_orth; u++)
          for (int v = 0; v < 3 && all_orth; v++)
            if (dot4(t3_list[i][u], t3_list[j][v]) != 0) all_orth = 0;
        if (all_orth) {
          for (int u = 0; u < 3; u++) {
            t6_list[n_t6][0][u] = t3_list[i][u];
            t6_list[n_t6][1][u] = t3_list[j][u];
          }
          n_t6++;
        }
      }
    }
    if (n_t6 != 16) { fprintf(stderr, "Expected 16 T_6 copies, got %d\n", n_t6); return 1; }
    printf("Discovered directly from F_4 Gram matrices: %d bases, %d S_8 copies, %d T_6 copies.\n",
           n_bases, n_s8, n_t6);

    /* 4. Exhaustive scan over ALL 2^24 = 16,777,216 raw subsets of F_4! */
    uint64_t adm_cnt = 0, tight_27_40 = 0, tight_49_72 = 0;
    int max_pop = -1, max_sc_27_40 = -1000000, max_sc_49_72 = -1000000;
    uint64_t pop_hist[25] = {0};

    for (uint32_t m = 0; m < (1u << 24); m++) {
        int bad = 0;
        for (int b = 0; b < 24; b++) {
            if ((m & bases[b]) == bases[b]) { bad = 1; break; }
        }
        if (bad) continue;
        adm_cnt++;
        int pop = popcount32(m);
        if (pop > max_pop) max_pop = pop;

        int sc1 = 20 * pop;
        for (int s = 0; s < 9; s++) {
            int m1 = ((m>>s8_list[s][0][0])&1) | (((m>>s8_list[s][0][1])&1)<<1)
                   | (((m>>s8_list[s][0][2])&1)<<2) | (((m>>s8_list[s][0][3])&1)<<3);
            int m2 = ((m>>s8_list[s][1][0])&1) | (((m>>s8_list[s][1][1])&1)<<1)
                   | (((m>>s8_list[s][1][2])&1)<<2) | (((m>>s8_list[s][1][3])&1)<<3);
            sc1 += S8_MAT[C4_LUT[m1]][C4_LUT[m2]];
        }
        int sc3 = 6 * pop;
        for (int t = 0; t < 16; t++) {
            int p1 = ((m>>t6_list[t][0][0])&1) + ((m>>t6_list[t][0][1])&1) + ((m>>t6_list[t][0][2])&1);
            int p2 = ((m>>t6_list[t][1][0])&1) + ((m>>t6_list[t][1][1])&1) + ((m>>t6_list[t][1][2])&1);
            sc1 += T6_MAT[p1][p2];
            sc3 += T6_THM3[p1][p2];
        }
        if (sc1 > max_sc_27_40) { max_sc_27_40 = sc1; tight_27_40 = 1; for (int z=0;z<25;z++) pop_hist[z]=0; pop_hist[pop]=1; }
        else if (sc1 == max_sc_27_40) { tight_27_40++; pop_hist[pop]++; }

        if (sc3 > max_sc_49_72) { max_sc_49_72 = sc3; tight_49_72 = 1; }
        else if (sc3 == max_sc_49_72) { tight_49_72++; }
    }

    printf("\n[F_4 Exhaustive 2^24 Verification (ZERO symmetry trust)]\n");
    printf("  Admissible masks       = %llu (expected 5808671)\n", (unsigned long long)adm_cnt);
    printf("  alpha(F_4)             = %d   (expected 17 -> 17/24)\n", max_pop);
    printf("  Thm 1 F_4 integer max  = %d   (target <= 306), tight masks = %llu\n",
           max_sc_27_40, (unsigned long long)tight_27_40);
    printf("  Thm 1 tight popcounts  =");
    for (int p = 0; p <= 24; p++) if (pop_hist[p]) printf(" (pop=%d: %llu)", p, (unsigned long long)pop_hist[p]);
    printf("\n");
    printf("  Thm 3 F_4 integer max  = %d   (target <= 98),  tight masks = %llu\n",
           max_sc_49_72, (unsigned long long)tight_49_72);

    /* 5. Exhaustive scan over ALL 729 x 4,096 = 2,985,984 raw pairs (M1, M2) in A_6 x P_12 of R_12! */
    int rA[729], nA = 0;
    for (int m = 0; m < 4096; m++) {
        if ((m & (m >> 6)) == 0) rA[nA++] = m;
    }
    if (nA != 729) { fprintf(stderr, "Expected 729 A_6 masks, got %d\n", nA); return 1; }

    int c4_tbl[4096][6] = {{0}}, c3_tbl[4096][4] = {{0}};
    for (int m = 0; m < 4096; m++) {
        for (int i = 0; i < 3; i++) {
            int m4 = ((m>>i)&1) | (((m>>(i+3))&1)<<1) | (((m>>(i+6))&1)<<2) | (((m>>(i+9))&1)<<3);
            c4_tbl[m][C4_LUT[m4]]++;
        }
        for (int i = 0; i < 4; i++) {
            int p3 = ((m>>i)&1) + ((m>>(i+4))&1) + ((m>>(i+8))&1);
            c3_tbl[m][p3]++;
        }
    }
    int max_r12 = -1000000;
    uint64_t tight_r12 = 0;
    for (int ia = 0; ia < 729; ia++) {
        int m1 = rA[ia];
        /* Precompute linear functionals for m1 */
        int w4[6] = {0}, w3[4] = {0};
        for (int u = 0; u < 6; u++) if (c4_tbl[m1][u])
            for (int v = 0; v < 6; v++) w4[v] += c4_tbl[m1][u] * S8_MAT[u][v];
        for (int u = 0; u < 4; u++) if (c3_tbl[m1][u])
            for (int v = 0; v < 4; v++) w3[v] += c3_tbl[m1][u] * T6_MAT[u][v];
        for (int m2 = 0; m2 < 4096; m2++) {
            int val = 0;
            for (int v = 0; v < 6; v++) val += w4[v] * c4_tbl[m2][v];
            for (int v = 0; v < 4; v++) val += w3[v] * c3_tbl[m2][v];
            int sc = -val;
            if (sc > max_r12) { max_r12 = sc; tight_r12 = 1; }
            else if (sc == max_r12) { tight_r12++; }
        }
    }
    printf("\n[R_12 Exhaustive 729 x 4096 = 2,985,984 Verification (ZERO symmetry trust)]\n");
    printf("  Thm 1 R_12 integer max = %d   (target <= 18),  tight pairs = %llu\n",
           max_r12, (unsigned long long)tight_r12);

    /* 6. Exhaustive scan over ALL 27 x 64 = 1,728 raw pairs (M1, M2) in A_3 x P_6 of R_6! */
    int max_r6 = -1000000;
    uint64_t r6_cnt = 0;
    for (int m1 = 0; m1 < 64; m1++) {
        if ((m1 & (m1 >> 3)) != 0) continue;
        int a1 = ((m1>>0)&1) + ((m1>>2)&1) + ((m1>>4)&1);
        int a2 = ((m1>>1)&1) + ((m1>>3)&1) + ((m1>>5)&1);
        for (int m2 = 0; m2 < 64; m2++) {
            r6_cnt++;
            int b1 = ((m2>>0)&1) + ((m2>>2)&1) + ((m2>>4)&1);
            int b2 = ((m2>>1)&1) + ((m2>>3)&1) + ((m2>>5)&1);
            int sc = -(T6_THM3[a1][b1] + T6_THM3[a1][b2] + T6_THM3[a2][b1] + T6_THM3[a2][b2]);
            if (sc > max_r6) max_r6 = sc;
        }
    }
    printf("\n[R_6 Exhaustive 27 x 64 = %llu Verification (ZERO symmetry trust)]\n", (unsigned long long)r6_cnt);
    printf("  Thm 3 R_6 integer max  = %d   (target <= 0)\n", max_r6);

    if (adm_cnt != 5808671 || max_pop != 17 || max_sc_27_40 != 306 || max_r12 != 18 || max_sc_49_72 != 98 || max_r6 != 0) {
        fprintf(stderr, "VERIFICATION FAILED!\n");
        return 1;
    }
    printf("\nALL ZERO-SYMMETRY-TRUST INTEGER BOUNDS PASSED!\n");
    printf("  Theorem 1: (306 + 18) / 480 = 324/480 = 27/40 = 0.675000\n");
    printf("  Theorem 3: (98  +  0) / 144 =  98/144 = 49/72 = 0.680556\n");
    return 0;
}

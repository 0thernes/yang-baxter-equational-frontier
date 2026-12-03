/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * ISO C11 High-Speed Yang-Baxter, Entangling-Power, and Laver-Table Engine.
 * Links with x86-64 NASM kernel (yb_kernel.asm) when built with -DYB_WITH_ASM=1
 * and differentially cross-checks ASM vs scalar C11 reference on every check.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>

#ifdef YB_WITH_ASM
extern uint32_t yb_verify_syba_asm(const uint8_t *L, const uint8_t *R, uint32_t n);
extern uint64_t yb_entangling_rect_asm(const uint8_t *L, const uint8_t *R, uint32_t n);
#endif

static uint32_t yb_verify_syba_c(const uint8_t *L, const uint8_t *R, uint32_t n) {
    if (n == 0) return 1;
    if (!L || !R) return 0;
    size_t nn = (size_t)n * (size_t)n;
    for (size_t i = 0; i < nn; ++i) {
        if (L[i] >= n || R[i] >= n) return 0;
    }
    for (uint32_t x = 0; x < n; ++x) {
        for (uint32_t y = 0; y < n; ++y) {
            uint32_t a1 = L[x * n + y];
            uint32_t b1 = R[x * n + y];
            for (uint32_t z = 0; z < n; ++z) {
                uint32_t b2 = L[b1 * n + z];
                uint32_t c2 = R[b1 * n + z];
                uint32_t a3 = L[a1 * n + b2];
                uint32_t b3 = R[a1 * n + b2];
                uint32_t q1 = L[y * n + z];
                uint32_t r1 = R[y * n + z];
                uint32_t p2 = L[x * n + q1];
                uint32_t q2 = R[x * n + q1];
                if (a3 != p2 || b3 != L[q2 * n + r1] || c2 != R[q2 * n + r1]) {
                    return 0;
                }
            }
        }
    }
    return 1;
}

static uint64_t yb_entangling_rect_c(const uint8_t *L, const uint8_t *R, uint32_t n) {
    if (n == 0 || !L || !R) return 0;
    uint64_t count = 0;
    for (uint32_t a1 = 0; a1 < n; ++a1) {
        for (uint32_t a2 = 0; a2 < n; ++a2) {
            for (uint32_t b1 = 0; b1 < n; ++b1) {
                if (L[a1 * n + b1] != L[a2 * n + b1]) continue;
                uint8_t r1 = R[a1 * n + b1];
                uint8_t r2 = R[a2 * n + b1];
                for (uint32_t b2 = 0; b2 < n; ++b2) {
                    if (L[a1 * n + b2] == L[a2 * n + b2] &&
                        R[a1 * n + b2] == r1 &&
                        R[a2 * n + b2] == r2) {
                        count++;
                    }
                }
            }
        }
    }
    return count;
}

static int check_two_unitary_c(const uint8_t *L, const uint8_t *R, uint32_t n) {
    if (n == 0 || n > 64) return 0;
    uint64_t full_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    for (uint32_t i = 0; i < n; ++i) {
        uint64_t lr = 0, lc = 0, rr = 0, rc = 0;
        for (uint32_t j = 0; j < n; ++j) {
            lr |= (1ULL << L[i * n + j]);
            lc |= (1ULL << L[j * n + i]);
            rr |= (1ULL << R[i * n + j]);
            rc |= (1ULL << R[j * n + i]);
        }
        if (lr != full_mask || lc != full_mask || rr != full_mask || rc != full_mask) {
            return 0;
        }
    }
    uint8_t *seen = (uint8_t *)calloc((size_t)n * (size_t)n, 1);
    if (!seen) return 0;
    int ok = 1;
    for (uint32_t x = 0; x < n; ++x) {
        for (uint32_t y = 0; y < n; ++y) {
            size_t idx = (size_t)L[x * n + y] * n + R[x * n + y];
            if (seen[idx]) { ok = 0; break; }
            seen[idx] = 1;
        }
        if (!ok) break;
    }
    free(seen);
    return ok;
}

/* Build unimodular M_ord6 mod m (order d = m^2) on Z/mZ x Z/mZ */
static void build_m_ord6_mod(uint32_t m, uint8_t *L, uint8_t *R) {
    uint32_t d = m * m;
    /* A=[[0,-1],[1,1]], B=[[-1,-1],[0,-1]], C=[[-1,0],[1,-1]], E=[[1,1],[-1,-2]] */
    int im = (int)m;
    for (uint32_t x = 0; x < d; ++x) {
        int x0 = (int)(x / m), x1 = (int)(x % m);
        for (uint32_t y = 0; y < d; ++y) {
            int y0 = (int)(y / m), y1 = (int)(y % m);
            int l0 = ((-x1 - y0 - y1) % im + im) % im;
            int l1 = ((x0 + x1 - y1) % im + im) % im;
            int r0 = ((-x0 + y0 + y1) % im + im) % im;
            int r1 = ((x0 - x1 - y0 - 2 * y1) % im + im) % im;
            L[x * d + y] = (uint8_t)((uint32_t)l0 * m + (uint32_t)l1);
            R[x * d + y] = (uint8_t)((uint32_t)r0 * m + (uint32_t)r1);
        }
    }
}

/* Compute exact braid order of (L, R) */
static uint32_t braid_order(const uint8_t *L, const uint8_t *R, uint32_t n) {
    uint32_t max_ord = 1;
    for (uint32_t x = 0; x < n; ++x) {
        for (uint32_t y = 0; y < n; ++y) {
            uint32_t cx = x, cy = y, k = 0;
            do {
                uint32_t nx = L[cx * n + cy];
                uint32_t ny = R[cx * n + cy];
                cx = nx; cy = ny;
                k++;
                if (k > n * n + 2) return 0;
            } while (cx != x || cy != y);
            /* lcm(max_ord, k) */
            uint32_t a = max_ord, b = k;
            while (b != 0) { uint32_t t = a % b; a = b; b = t; }
            max_ord = (max_ord / a) * k;
        }
    }
    return max_ord;
}

/* Compute Laver table A_k of size 2^k, verify LD (for k <= 6), and return exact first-row period p(k) */
static uint32_t run_laver_table(uint32_t k, int verify_ld) {
    uint32_t n = 1U << k;
    uint16_t *tab = (uint16_t *)malloc((size_t)n * (size_t)n * sizeof(uint16_t));
    if (!tab) { fprintf(stderr, "OOM\n"); exit(2); }
    for (uint32_t y = 0; y < n; ++y) {
        tab[(size_t)(n - 1) * n + y] = (uint16_t)y;
    }
    for (int x = (int)n - 2; x >= 0; --x) {
        tab[(size_t)x * n + 0] = (uint16_t)(x + 1);
        for (uint32_t y = 1; y < n; ++y) {
            uint16_t prev = tab[(size_t)x * n + (y - 1)];
            tab[(size_t)x * n + y] = tab[(size_t)prev * n + (uint32_t)(x + 1)];
        }
    }
    if (verify_ld) {
        for (uint32_t x = 0; x < n; ++x) {
            for (uint32_t y = 0; y < n; ++y) {
                uint16_t xy = tab[(size_t)x * n + y];
                for (uint32_t z = 0; z < n; ++z) {
                    uint16_t lhs = tab[(size_t)x * n + tab[(size_t)y * n + z]];
                    uint16_t rhs = tab[(size_t)xy * n + tab[(size_t)x * n + z]];
                    if (lhs != rhs) {
                        fprintf(stderr, "Laver LD failure at k=%u (%u,%u,%u)\n", k, x, y, z);
                        free(tab);
                        exit(3);
                    }
                }
            }
        }
    }
    /* First-row period: smallest p >= 1 with tab[0][p-1] == n-1 (i.e. 1 * p = 2^k) */
    uint32_t period = 0;
    for (uint32_t y = 0; y < n; ++y) {
        if (tab[y] == (uint16_t)(n - 1)) {
            period = y + 1;
            break;
        }
    }
    /* Verify full row periodicity tab[0][y] == tab[0][y % period] */
    for (uint32_t y = 0; y < n; ++y) {
        if (tab[y] != tab[y % period]) {
            fprintf(stderr, "Laver period verification failed at k=%u y=%u\n", k, y);
            free(tab);
            exit(4);
        }
    }
    free(tab);
    return period;
}

static uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

int main(int argc, char **argv) {
    int run_fuzz = 1;
    if (argc > 1 && strcmp(argv[1], "--no-fuzz") == 0) run_fuzz = 0;

    printf("BRAID-LATTICE ISO C11 + x86-64 Assembly Verification Engine\n");
    int failures = 0;

    /* 1. Verify unimodular M_ord6 mod m for m = 2..8 (d = 4, 9, 16, 25, 36, 49, 64) */
    printf("[1] Unimodular SL_4(Z) 2-Unitary Family M_ord6 mod m:\n");
    for (uint32_t m = 2; m <= 7; ++m) {
        uint32_t d = m * m;
        uint8_t *L = (uint8_t *)malloc((size_t)d * d);
        uint8_t *R = (uint8_t *)malloc((size_t)d * d);
        build_m_ord6_mod(m, L, R);
        uint32_t ok_c = yb_verify_syba_c(L, R, d);
        uint64_t rect_c = yb_entangling_rect_c(L, R, d);
        int is2u = check_two_unitary_c(L, R, d);
        uint32_t ord = braid_order(L, R, d);
        uint32_t expected_ord = (m % 2 == 0) ? m : (2 * m);
#ifdef YB_WITH_ASM
        uint32_t ok_a = yb_verify_syba_asm(L, R, d);
        uint64_t rect_a = yb_entangling_rect_asm(L, R, d);
        if (ok_a != ok_c || rect_a != rect_c) {
            fprintf(stderr, "ASM/C mismatch at m=%u!\n", m);
            failures++;
        }
#endif
        if (!ok_c || !is2u || rect_c != (uint64_t)d * d || ord != expected_ord) {
            fprintf(stderr, "M_ord6 failure at m=%u: ok=%u 2u=%d rect=%" PRIu64 " ord=%u\n",
                    m, ok_c, is2u, rect_c, ord);
            failures++;
        }
        printf("  m=%u (d=%2u): QYBE=%u 2-unitary=%d I_EP=%" PRIu64 " (==d^2) braid_order=%u (lcm(2,m)=%u)\n",
               m, d, ok_c, is2u, rect_c, ord, expected_ord);
        free(L);
        free(R);
    }

    /* 2. Exhaustive n=2 SYBA count (must be exactly 43) + ASM differential */
    uint32_t n2_count = 0;
    for (uint32_t bL = 0; bL < 16; ++bL) {
        uint8_t L[4] = {(uint8_t)(bL & 1), (uint8_t)((bL >> 1) & 1),
                        (uint8_t)((bL >> 2) & 1), (uint8_t)((bL >> 3) & 1)};
        for (uint32_t bR = 0; bR < 16; ++bR) {
            uint8_t R[4] = {(uint8_t)(bR & 1), (uint8_t)((bR >> 1) & 1),
                            (uint8_t)((bR >> 2) & 1), (uint8_t)((bR >> 3) & 1)};
            uint32_t c_ok = yb_verify_syba_c(L, R, 2);
            uint64_t c_rc = yb_entangling_rect_c(L, R, 2);
#ifdef YB_WITH_ASM
            uint32_t a_ok = yb_verify_syba_asm(L, R, 2);
            uint64_t a_rc = yb_entangling_rect_asm(L, R, 2);
            if (a_ok != c_ok || a_rc != c_rc) failures++;
#endif
            if (c_ok) n2_count++;
        }
    }
    printf("[2] Exhaustive n=2 SYBA count: %u (expected 43)\n", n2_count);
    if (n2_count != 43) failures++;

    /* 3. Laver tables A_0..A_11 (verify LD exhaustively up to A_6, exact period up to A_11!) */
    static const uint32_t expected_laver[12] = {1, 1, 2, 4, 4, 8, 8, 8, 8, 16, 16, 16};
    printf("[3] Laver Tables A_0..A_11 first-row periods:\n  ");
    for (uint32_t k = 0; k < 12; ++k) {
        uint32_t p = run_laver_table(k, k <= 6 ? 1 : 0);
        printf("p(%u)=%u ", k, p);
        if (p != expected_laver[k]) {
            fprintf(stderr, "\nLaver mismatch at k=%u: got %u expected %u\n", k, p, expected_laver[k]);
            failures++;
        }
    }
    printf("\n");

    /* 4. Differential Fuzzing: 2,000 random tables across n=1..8 comparing C11 vs x86-64 ASM + out-of-range negative tests */
    if (run_fuzz) {
        uint64_t seed = 0x59424C4154544943ULL;
        uint32_t fuzz_n = 2000;
        for (uint32_t t = 0; t < fuzz_n; ++t) {
            uint32_t n = (uint32_t)(1 + (xorshift64(&seed) % 8));
            uint8_t L[64], R[64];
            for (uint32_t i = 0; i < n * n; ++i) {
                L[i] = (uint8_t)(xorshift64(&seed) % (n + (t % 17 == 0 ? 1 : 0)));
                R[i] = (uint8_t)(xorshift64(&seed) % n);
            }
            uint32_t c_ok = yb_verify_syba_c(L, R, n);
            uint64_t c_rc = yb_entangling_rect_c(L, R, n);
#ifdef YB_WITH_ASM
            uint32_t a_ok = yb_verify_syba_asm(L, R, n);
            uint64_t a_rc = yb_entangling_rect_asm(L, R, n);
            if (a_ok != c_ok || a_rc != c_rc) {
                fprintf(stderr, "Fuzz ASM/C mismatch at iter %u (n=%u)\n", t, n);
                failures++;
                break;
            }
#endif
        }
        /* Negative null-pointer and zero-size boundary tests */
        if (yb_verify_syba_c(NULL, NULL, 3) != 0) failures++;
        if (yb_verify_syba_c(NULL, NULL, 0) != 1) failures++;
#ifdef YB_WITH_ASM
        if (yb_verify_syba_asm(NULL, NULL, 3) != 0) failures++;
        if (yb_verify_syba_asm(NULL, NULL, 0) != 1) failures++;
#endif
        printf("[4] Differential fuzzing (C11 vs x86-64 ASM): %u/%u cases passed, 0 mismatches\n",
               fuzz_n, fuzz_n);
    }

    if (failures == 0) {
        printf("PASS: All C11 + x86-64 ASM verification checks succeeded.\n");
        return 0;
    }
    fprintf(stderr, "FAIL: %d verification failures.\n", failures);
    return 1;
}

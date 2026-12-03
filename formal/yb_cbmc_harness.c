/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Alexander Stephen Donahue */
/* CBMC bounded model checking harness for the finite SYBA QYBE & bi-Latin checker.
 * Run with: cbmc formal/yb_cbmc_harness.c --bounds-check --pointer-check --signed-overflow-check
 */
#include <assert.h>
#include <stdint.h>

#ifdef __CPROVER
extern uint8_t nondet_uchar(void);
#else
static uint8_t nondet_uchar(void) { return 0; }
#endif

#define N_BOUND 2

static int cbmc_check_qybe(const uint8_t L[N_BOUND * N_BOUND], const uint8_t R[N_BOUND * N_BOUND]) {
    for (int x = 0; x < N_BOUND; ++x) {
        for (int y = 0; y < N_BOUND; ++y) {
            for (int z = 0; z < N_BOUND; ++z) {
                uint8_t xyL = L[x * N_BOUND + y];
                uint8_t xyR = R[x * N_BOUND + y];
                uint8_t yzL = L[y * N_BOUND + z];
                uint8_t yzR = R[y * N_BOUND + z];
                assert(xyL < N_BOUND && xyR < N_BOUND && yzL < N_BOUND && yzR < N_BOUND);
                uint8_t lhs1 = L[x * N_BOUND + yzL];
                uint8_t mid = L[xyR * N_BOUND + z];
                uint8_t rhs1 = L[xyL * N_BOUND + mid];
                if (lhs1 != rhs1) return 0;
                uint8_t lhs2 = R[xyL * N_BOUND + mid];
                uint8_t t = R[x * N_BOUND + yzL];
                uint8_t rhs2 = L[t * N_BOUND + yzR];
                if (lhs2 != rhs2) return 0;
                uint8_t lhs3 = R[xyR * N_BOUND + z];
                uint8_t rhs3 = R[t * N_BOUND + yzR];
                if (lhs3 != rhs3) return 0;
            }
        }
    }
    return 1;
}

static int cbmc_check_bi_latin(const uint8_t L[N_BOUND * N_BOUND], const uint8_t R[N_BOUND * N_BOUND]) {
    for (int i = 0; i < N_BOUND; ++i) {
        if (L[i * N_BOUND + 0] == L[i * N_BOUND + 1]) return 0;
        if (L[0 * N_BOUND + i] == L[1 * N_BOUND + i]) return 0;
        if (R[i * N_BOUND + 0] == R[i * N_BOUND + 1]) return 0;
        if (R[0 * N_BOUND + i] == R[1 * N_BOUND + i]) return 0;
    }
    return 1;
}

int main(void) {
    uint8_t L[N_BOUND * N_BOUND];
    uint8_t R[N_BOUND * N_BOUND];
    for (int i = 0; i < N_BOUND * N_BOUND; ++i) {
        L[i] = (uint8_t)(nondet_uchar() % N_BOUND);
        R[i] = (uint8_t)(nondet_uchar() % N_BOUND);
    }
    int qybe = cbmc_check_qybe(L, R);
    int bilatin = cbmc_check_bi_latin(L, R);
    /* No 2-unitary (hence no bi-Latin QYBE) solution exists at order n = 2. */
    if (qybe && bilatin) {
        int seen[N_BOUND * N_BOUND] = {0};
        int unitary = 1;
        for (int x = 0; x < N_BOUND; ++x) {
            for (int y = 0; y < N_BOUND; ++y) {
                int idx = L[x * N_BOUND + y] * N_BOUND + R[x * N_BOUND + y];
                if (seen[idx]) unitary = 0;
                seen[idx] = 1;
            }
        }
        assert(!unitary);
    }
    return 0;
}

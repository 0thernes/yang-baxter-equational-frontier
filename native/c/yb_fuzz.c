/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Alexander Stephen Donahue */
/* libFuzzer harness for the ISO C11 SYBA QYBE & entangling-rectangle kernel.
 * Build with: clang -O2 -g -fsanitize=fuzzer,address,undefined native/c/yb_fuzz.c -o native/build/yb_fuzz
 */
#include <stddef.h>
#include <stdint.h>
#include <assert.h>

static int fuzz_check_qybe(int n, const uint8_t *L, const uint8_t *R) {
    for (int x = 0; x < n; ++x) {
        for (int y = 0; y < n; ++y) {
            uint8_t xyL = L[x * n + y];
            uint8_t xyR = R[x * n + y];
            for (int z = 0; z < n; ++z) {
                uint8_t yzL = L[y * n + z];
                uint8_t yzR = R[y * n + z];
                uint8_t mid = L[xyR * n + z];
                if (L[x * n + yzL] != L[xyL * n + mid]) return 0;
                uint8_t t = R[x * n + yzL];
                if (R[xyL * n + mid] != L[t * n + yzR]) return 0;
                if (R[xyR * n + z] != R[t * n + yzR]) return 0;
            }
        }
    }
    return 1;
}

static uint64_t fuzz_entangling_rects(int n, const uint8_t *L, const uint8_t *R) {
    uint64_t cnt = 0;
    for (int a1 = 0; a1 < n; ++a1) {
        for (int a2 = 0; a2 < n; ++a2) {
            for (int b1 = 0; b1 < n; ++b1) {
                if (L[a1 * n + b1] != L[a2 * n + b1]) continue;
                for (int b2 = 0; b2 < n; ++b2) {
                    if (L[a1 * n + b2] == L[a2 * n + b2] &&
                        R[a1 * n + b1] == R[a1 * n + b2] &&
                        R[a2 * n + b1] == R[a2 * n + b2]) {
                        cnt++;
                    }
                }
            }
        }
    }
    return cnt;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 9) return 0;
    int n = (data[0] % 4) + 2; /* orders 2..5 */
    size_t need = (size_t)(2 * n * n);
    if (size < 1 + need) return 0;
    uint8_t L[25], R[25], Lm[25], Rm[25];
    for (int i = 0; i < n * n; ++i) {
        L[i] = data[1 + i] % (uint8_t)n;
        R[i] = data[1 + n * n + i] % (uint8_t)n;
    }
    /* Mirror dual: L'(x,y) = R(y,x), R'(x,y) = L(y,x) */
    for (int x = 0; x < n; ++x) {
        for (int y = 0; y < n; ++y) {
            Lm[x * n + y] = R[y * n + x];
            Rm[x * n + y] = L[y * n + x];
        }
    }
    /* Metamorphic invariant: QYBE holds iff mirror QYBE holds */
    assert(fuzz_check_qybe(n, L, R) == fuzz_check_qybe(n, Lm, Rm));
    uint64_t iep = fuzz_entangling_rects(n, L, R);
    assert(iep >= (uint64_t)(n * n) && iep <= (uint64_t)(n * n * n * n));
    return 0;
}

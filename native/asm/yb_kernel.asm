; SPDX-License-Identifier: Apache-2.0
; Copyright (c) 2026 Alexander Stephen Donahue
;
; x86-64 NASM Assembly Kernel for Set-Theoretic Quantum Yang-Baxter Verification
; Supports both Windows x64 (COFF win64, default) and Linux x86-64 (ELF64, -DLINUX).
;
; Exports:
;   uint32_t yb_verify_syba_asm(const uint8_t *L, const uint8_t *R, uint32_t n)
;     Returns 1 iff (L, R) of size n x n satisfies all 3 coupled QYBE equations
;     and range bounds (< n) for every triple (x, y, z) in {0..n-1}^3; else 0.
;
;   uint64_t yb_entangling_rect_asm(const uint8_t *L, const uint8_t *R, uint32_t n)
;     Returns exact quartic partial-transpose trace invariant:
;       I_EP = #{(a1, a2, b1, b2) : L[a1,b1]=L[a2,b1] & L[a1,b2]=L[a2,b2] &
;                                   R[a1,b1]=R[a1,b2] & R[a2,b1]=R[a2,b2]}

default rel
section .text

global yb_verify_syba_asm
global yb_entangling_rect_asm

; ---------------------------------------------------------------------------
; uint32_t yb_verify_syba_asm(const uint8_t *L, const uint8_t *R, uint32_t n)
; ---------------------------------------------------------------------------
yb_verify_syba_asm:
    push    rbx
    push    rbp
    push    r12
    push    r13
    push    r14
    push    r15
%ifndef LINUX
    push    rdi
    push    rsi
    mov     r12, rcx        ; r12 = L
    mov     r13, rdx        ; r13 = R
    mov     r14d, r8d       ; r14 = n (zero-extended)
%else
    mov     r12, rdi        ; r12 = L
    mov     r13, rsi        ; r13 = R
    mov     r14d, edx       ; r14 = n (zero-extended)
%endif

    ; Handle n == 0 (vacuously valid) or null pointers
    test    r14, r14
    jz      .syba_ok
    test    r12, r12
    jz      .syba_fail
    test    r13, r13
    jz      .syba_fail

    ; First check range: every entry of L and R is < n
    mov     rax, r14
    imul    rax, r14        ; rax = n * n
    xor     rcx, rcx
.range_loop:
    movzx   edx, byte [r12 + rcx]
    cmp     rdx, r14
    jae     .syba_fail
    movzx   edx, byte [r13 + rcx]
    cmp     rdx, r14
    jae     .syba_fail
    inc     rcx
    cmp     rcx, rax
    jb      .range_loop

    ; Triple loop: x in 0..n-1, y in 0..n-1, z in 0..n-1
    ; Use rbp = x, rbx = y, r15 = z
    xor     rbp, rbp        ; x = 0
.loop_x:
    xor     rbx, rbx        ; y = 0
.loop_y:
    ; Compute idx_xy = x * n + y
    mov     rax, rbp
    imul    rax, r14
    add     rax, rbx
    movzx   r8, byte [r12 + rax]   ; r8  = a1 = L[x, y]
    movzx   r9, byte [r13 + rax]   ; r9  = b1 = R[x, y]
    ; Precompute a1*n in r10, b1*n in r11, y*n in rdi, x*n in rsi
    mov     r10, r8
    imul    r10, r14        ; r10 = a1 * n
    mov     r11, r9
    imul    r11, r14        ; r11 = b1 * n
    mov     rdi, rbx
    imul    rdi, r14        ; rdi = y * n
    mov     rsi, rbp
    imul    rsi, r14        ; rsi = x * n

    xor     r15, r15        ; z = 0
.loop_z:
    ; b2 = L[b1, z], c2 = R[b1, z]
    lea     rax, [r11 + r15]
    movzx   rcx, byte [r12 + rax]  ; rcx = b2
    movzx   rdx, byte [r13 + rax]  ; rdx = c2

    ; a3 = L[a1, b2], b3 = R[a1, b2]
    lea     rax, [r10 + rcx]
    movzx   r8, byte [r12 + rax]   ; r8  = a3  (note: a1 no longer needed, r10 holds a1*n!)
    movzx   r9, byte [r13 + rax]   ; r9  = b3

    ; q1 = L[y, z], r1 = R[y, z]
    lea     rax, [rdi + r15]
    movzx   rcx, byte [r12 + rax]  ; rcx = q1
    ; save c2 on stack or check later? Wait: let's keep r1 in rax!
    push    rdx                    ; [rsp] = c2
    movzx   rdx, byte [r13 + rax]  ; rdx = r1

    ; p2 = L[x, q1], q2 = R[x, q1]
    lea     rax, [rsi + rcx]
    movzx   rcx, byte [r12 + rax]  ; rcx = p2
    cmp     r8, rcx                ; YB1: a3 == p2 ?
    jne     .syba_fail_pop

    movzx   rax, byte [r13 + rax]  ; rax = q2
    imul    rax, r14               ; rax = q2 * n
    add     rax, rdx               ; rax = q2 * n + r1

    movzx   rcx, byte [r12 + rax]  ; rcx = L[q2, r1]
    cmp     r9, rcx                ; YB2: b3 == L[q2, r1] ?
    jne     .syba_fail_pop

    movzx   rcx, byte [r13 + rax]  ; rcx = R[q2, r1]
    pop     rdx                    ; rdx = c2
    cmp     rdx, rcx               ; YB3: c2 == R[q2, r1] ?
    jne     .syba_fail

    inc     r15
    cmp     r15, r14
    jb      .loop_z

    inc     rbx
    cmp     rbx, r14
    jb      .loop_y

    inc     rbp
    cmp     rbp, r14
    jb      .loop_x

.syba_ok:
    mov     eax, 1
    jmp     .syba_ret

.syba_fail_pop:
    pop     rdx
.syba_fail:
    xor     eax, eax

.syba_ret:
%ifndef LINUX
    pop     rsi
    pop     rdi
%endif
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbp
    pop     rbx
    ret

; ---------------------------------------------------------------------------
; uint64_t yb_entangling_rect_asm(const uint8_t *L, const uint8_t *R, uint32_t n)
; ---------------------------------------------------------------------------
yb_entangling_rect_asm:
    push    rbx
    push    rbp
    push    r12
    push    r13
    push    r14
    push    r15
%ifndef LINUX
    push    rdi
    push    rsi
    mov     r12, rcx        ; r12 = L
    mov     r13, rdx        ; r13 = R
    mov     r14d, r8d       ; r14 = n
%else
    mov     r12, rdi        ; r12 = L
    mov     r13, rsi        ; r13 = R
    mov     r14d, edx       ; r14 = n
%endif

    xor     rax, rax        ; count = 0
    test    r14, r14
    jz      .rect_ret
    test    r12, r12
    jz      .rect_ret
    test    r13, r13
    jz      .rect_ret

    ; Outer loops: a1 (rbp), a2 (rbx)
    ; Store row pointers directly:
    ;   r10 = L + a1*n,  r11 = L + a2*n
    ;   rsi = R + a1*n,  rcx-temp -> keep R_a2 in stack or compute via offset!
    ; Even cleaner: keep offset1 = a1*n in r10, offset2 = a2*n in r11? No:
    ;   r10 = L + a1*n, r11 = L + a2*n, rsi = R - L (constant delta!),
    ;   Wait: no 3-reg addressing! Just keep:
    ;     [rsp]     = R + a1*n
    ;     [rsp + 8] = R + a2*n
    sub     rsp, 16
    xor     rbp, rbp        ; a1 = 0
.r_a1:
    mov     r10, rbp
    imul    r10, r14        ; r10 = a1 * n
    lea     rsi, [r13 + r10]
    mov     [rsp], rsi      ; [rsp] = R + a1*n
    add     r10, r12        ; r10 = L + a1*n

    xor     rbx, rbx        ; a2 = 0
.r_a2:
    mov     r11, rbx
    imul    r11, r14        ; r11 = a2 * n
    lea     rsi, [r13 + r11]
    mov     [rsp + 8], rsi  ; [rsp + 8] = R + a2*n
    add     r11, r12        ; r11 = L + a2*n

    xor     r15, r15        ; b1 = 0
.r_b1:
    ; Check L[a1, b1] == L[a2, b1]
    movzx   ecx, byte [r10 + r15]
    movzx   edx, byte [r11 + r15]
    cmp     ecx, edx
    jne     .r_next_b1

    ; Load R[a1, b1] in r8d, R[a2, b1] in r9d
    mov     rsi, [rsp]
    movzx   r8d, byte [rsi + r15]
    mov     rsi, [rsp + 8]
    movzx   r9d, byte [rsi + r15]

    xor     rdi, rdi        ; b2 = 0
.r_b2:
    movzx   ecx, byte [r10 + rdi]
    movzx   edx, byte [r11 + rdi]
    cmp     ecx, edx
    jne     .r_next_b2
    mov     rsi, [rsp]
    movzx   ecx, byte [rsi + rdi]
    cmp     ecx, r8d
    jne     .r_next_b2
    mov     rsi, [rsp + 8]
    movzx   ecx, byte [rsi + rdi]
    cmp     ecx, r9d
    jne     .r_next_b2
    inc     rax
.r_next_b2:
    inc     rdi
    cmp     rdi, r14
    jb      .r_b2

.r_next_b1:
    inc     r15
    cmp     r15, r14
    jb      .r_b1

    inc     rbx
    cmp     rbx, r14
    jb      .r_a2

    inc     rbp
    cmp     rbp, r14
    jb      .r_a1

    add     rsp, 16
.rect_ret:
%ifndef LINUX
    pop     rsi
    pop     rdi
%endif
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbp
    pop     rbx
    ret

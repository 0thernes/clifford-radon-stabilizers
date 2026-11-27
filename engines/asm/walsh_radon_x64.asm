; SPDX-License-Identifier: Apache-2.0
; Copyright (c) 2026 Alexander Stephen Donahue
;
; Cross-ABI x86-64 NASM Assembly Kernels for Binary Radon / Walsh-Hadamard Transform:
;   void fwht_i64_x64(int64_t *buf, uint64_t n);
;   uint64_t count_odd_nonzero_x64(const int64_t *buf, uint64_t n);
;
; Supports both Windows x64 (-DWIN64, rcx/rdx) and System V AMD64 (rdi/rsi).

default rel
section .text

global fwht_i64_x64
global count_odd_nonzero_x64

; -----------------------------------------------------------------------------
; void fwht_i64_x64(int64_t *buf, uint64_t n)
; In-place exact int64 Fast Walsh-Hadamard Transform (n must be a power of 2).
; -----------------------------------------------------------------------------
fwht_i64_x64:
    push rbx
    push r12
    push r13
    push r14
%ifdef WIN64
    ; Windows x64: rcx = buf, rdx = n
    mov r8, rcx         ; r8 = buf
    mov r9, rdx         ; r9 = n
%else
    ; System V AMD64: rdi = buf, rsi = n
    mov r8, rdi         ; r8 = buf
    mov r9, rsi         ; r9 = n
%endif
    mov r10, 1          ; len = 1
.outer_len:
    cmp r10, r9
    jae .done
    mov r11, r10
    shl r11, 1          ; step = 2 * len
    xor r12, r12        ; i = 0
.mid_block:
    cmp r12, r9
    jae .next_len
    xor r13, r13        ; j = 0
.inner_bfly:
    cmp r13, r10
    jae .next_block
    mov r14, r12
    add r14, r13        ; idx0 = i + j
    mov rbx, r14
    add rbx, r10        ; idx1 = i + j + len
    mov rax, [r8 + r14*8]
    mov rcx, [r8 + rbx*8]
    mov rdx, rax
    add rax, rcx        ; u + v
    sub rdx, rcx        ; u - v
    mov [r8 + r14*8], rax
    mov [r8 + rbx*8], rdx
    inc r13
    jmp .inner_bfly
.next_block:
    add r12, r11
    jmp .mid_block
.next_len:
    shl r10, 1
    jmp .outer_len
.done:
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; -----------------------------------------------------------------------------
; uint64_t count_odd_nonzero_x64(const int64_t *buf, uint64_t n)
; Counts indices k in [1, n) where buf[k] is odd (verifying Theorem 3a parity!).
; -----------------------------------------------------------------------------
count_odd_nonzero_x64:
%ifdef WIN64
    mov r8, rcx         ; buf
    mov r9, rdx         ; n
%else
    mov r8, rdi         ; buf
    mov r9, rsi         ; n
%endif
    xor rax, rax        ; count = 0
    mov r10, 1          ; k = 1 (skip w = 0)
.loop_odd:
    cmp r10, r9
    jae .odd_done
    mov rcx, [r8 + r10*8]
    and rcx, 1
    add rax, rcx
    inc r10
    jmp .loop_odd
.odd_done:
    ret

%ifndef WIN64
section .note.GNU-stack noalloc noexec nowrite progbits
%endif

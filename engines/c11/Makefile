# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue

CC ?= gcc
CFLAGS := -std=c11 -Wall -Wextra -Werror -O2
SANFLAGS := -fsanitize=address,undefined -g

.PHONY: all sanitize fuzz cbmc clean

all: stab_verify

stab_verify: stab_verify.c
	$(CC) $(CFLAGS) stab_verify.c -lm -o stab_verify

sanitize: stab_verify.c
	$(CC) $(CFLAGS) $(SANFLAGS) stab_verify.c -lm -o stab_verify_asan
	./stab_verify_asan --fuzz 100000

fuzz: fuzz_radon.c
	clang -O2 -g -fsanitize=fuzzer,address,undefined fuzz_radon.c -lm -o fuzz_radon
	./fuzz_radon -runs=100000

cbmc: fuzz_radon.c
	cbmc --z3 -DCBMC fuzz_radon.c --bounds-check --pointer-check --signed-overflow-check --unwind 12 --unwinding-assertions

clean:
	rm -f stab_verify stab_verify_asan fuzz_radon

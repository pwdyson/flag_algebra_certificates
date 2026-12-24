# SPDX-FileCopyrightText: 2026 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
# Builds the checker programs into bin/. Needs a C11 compiler with signed __int128 (GCC or Clang, 64-bit).
CC ?= cc
CFLAGS ?= -std=c11 -O2 -Wall -Wno-misleading-indentation
PROGS = bin/score9 bin/local_check bin/jenum bin/overlap36 bin/overlap36_mutant bin/noreg6 bin/regtypes bin/poolext bin/geext

all: $(PROGS)

bin/%: src/%.c
	@mkdir -p bin
	$(CC) $(CFLAGS) -o $@ $<

bin/local_check: src/local_check.c src/score9.c
	@mkdir -p bin
	$(CC) $(CFLAGS) -o $@ src/local_check.c

bin/overlap36_mutant: src/overlap36.c
	@mkdir -p bin
	$(CC) $(CFLAGS) -DMUTANT=1 -o $@ $<

clean:
	rm -rf bin

.PHONY: all clean

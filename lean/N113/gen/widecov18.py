#!/usr/bin/env python3
"""widecov18.py OUT.lean -- NineCov.lean for lists of up to 262,080 windows (as widecov.py): index of 18 bits, hints idx + flip * 2^18 + p * 2^19 of 55 bits (idx >= 262080: regular).
Namespace N113.Wide18."""
import sys
t = open('N113/NineCov.lean').read()
for x, y in (('idx + flip * 2^16 + p * 2^17', 'idx + flip * 2^18 + p * 2^19'), ('Nat.shiftRight h 17', 'Nat.shiftRight h 19'), ('Nat.shiftRight h 16', 'Nat.shiftRight h 18'), ('Nat.land h 65535', 'Nat.land h 262143'), ('65520', '262080'), ('N113.Nine\n', 'N113.Wide18\n'), ('gen/ninecov.py', 'gen/widecov18.py')):
    assert x in t, x; t = t.replace(x, y)
open(sys.argv[1], 'w').write(t)

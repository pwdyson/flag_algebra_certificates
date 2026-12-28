#!/usr/bin/env python3
"""widecov.py OUT.lean -- NineCov.lean for lists of up to 131,040 windows: index of 17 bits, hints idx + flip * 2^17 + p * 2^18 (idx >= 131040: regular). Namespace N113.Wide."""
import sys
t = open('N113/NineCov.lean').read()
for x, y in (('idx + flip * 2^16 + p * 2^17', 'idx + flip * 2^17 + p * 2^18'), ('Nat.shiftRight h 17', 'Nat.shiftRight h 18'), ('Nat.shiftRight h 16', 'Nat.shiftRight h 17'), ('Nat.land h 65535', 'Nat.land h 131071'), ('65520', '131040'), ('N113.Nine\n', 'N113.Wide\n'), ('gen/ninecov.py', 'gen/widecov.py')):
    assert x in t, x; t = t.replace(x, y)
open(sys.argv[1], 'w').write(t)

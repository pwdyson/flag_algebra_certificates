#!/usr/bin/env python3
"""cases19.py OUTDIR JOBS D [COUNT SEED] -- data for Lean (GlueTab.lean) of the cases of N_6(4,5) at 19 with largest degree D: A = a graph of graphs/eq6_3_5_n<D>.g6, B = a graph of an unavoidable set (SETS)
plus free vertices, 19 vertices in all. COUNT: a random sample (default: every case). gluecnf writes the clauses, CaDiCaL refutes them, mkcase19.py trims the refutation and writes OUTDIR/D<D>_<a>_<b>.bin.
A case with more than 2^17 clauses is split on the pairs (0, D) and (1, D) into four files ..._<xy>.bin (1 edge, 0 no edge). One line per case on stdout. Existing files are kept. Stop: touch OUTDIR/STOP.
Environment: GLUECNF, CADICAL (the two programs)."""
import sys, os, subprocess, time, random
from multiprocessing import Pool
H = os.path.dirname(os.path.abspath(__file__))
SETS = {**{D: (11 - D, 'b11_7') for D in range(1, 7)}, 7: (3, 'b11_8'), 8: (3, 'b10_7w'), 9: (3, 'b9_6'), 10: (3, 'b8_5'), 11: (6, 'b7_1')}      # number of free vertices of B, unavoidable set (b7_1: one vertex)
lines = lambda f: [l.split()[0] for l in open(f)]
A = lambda D: lines(f'{H}/graphs/eq6_3_5_n{D}.g6'); B = lambda D: lines(f'{H}/hit/{SETS[D][1]}.txt')
def one(out, D, name, ga, gb, extra):
    x = f'{out}/tmp/{name}'; final = f'{out}/{name}.bin'
    r = subprocess.run([os.environ['GLUECNF'], '6', '15', '0', str(D), ga, f'{SETS[D][0]}+{gb}', x + '.tag', *extra], stdout=open(x + '.cnf', 'w')); assert r.returncode == 0
    r = subprocess.run([os.environ['CADICAL'], '--stabilize=0', '-t', '1800', '-q', '-n', '--lrat', '--no-binary', x + '.cnf', x + '.lrat'], stdout=subprocess.DEVNULL).returncode
    if r != 20: return f'NOT REFUTED (cadical: exit {r})'
    r = subprocess.run([sys.executable, '-I', '-B', H + '/mkcase19.py', x + '.cnf', x + '.tag', x + '.lrat', final + '.part'], capture_output=True, text=True)
    for e in ('.cnf', '.tag', '.lrat'): os.remove(x + e)
    if r.returncode: return 'TOO MANY CLAUSES' if 'assert k < 1 << (q - 1)' in r.stderr else 'ERROR ' + r.stderr.strip().split('\n')[-1]
    os.rename(final + '.part', final); return 'UNSATISFIABLE ' + r.stdout.split(', W ')[0]
def case(arg):
    out, D, a, b, ga, gb = arg; name = f'D{D}_{a}_{b}'; parts = [(f'{name}_{p}{q}', [f'0:{D}:{p}', f'1:{D}:{q}']) for p in (0, 1) for q in (0, 1)]; ok = lambda n: os.path.exists(f'{out}/{n}.bin')
    if os.path.exists(out + '/STOP'): return f'{a} {b} STOPPED'
    if ok(name) or all(ok(n) for n, _ in parts): return f'{a} {b} there'
    t = time.time(); r = 'TOO MANY CLAUSES' if any(ok(n) for n, _ in parts) else one(out, D, name, ga, gb, [])
    if r == 'TOO MANY CLAUSES': r = 'split: ' + '; '.join('there' if ok(n) else one(out, D, n, ga, gb, e) for n, e in parts)
    return f'{a} {b} {r}, {time.time() - t:.1f} s'
if __name__ == '__main__':
    out, jobs, D = os.path.abspath(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); os.makedirs(out + '/tmp', exist_ok=True)
    todo = [(out, D, a, b, ga, gb) for a, ga in enumerate(A(D), 1) for b, gb in enumerate(B(D), 1)]
    if len(sys.argv) > 4: todo = random.Random(int(sys.argv[5])).sample(todo, min(len(todo), int(sys.argv[4])))
    with Pool(jobs) as p:
        for r in p.imap_unordered(case, todo): print(time.strftime('[%Y-%m-%d %H:%M:%S]'), f'D {D}', r, flush=True)

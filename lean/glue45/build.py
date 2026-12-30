#!/usr/bin/env python3
"""build.py 19|16 OUTDIR [JOBS] -- the complete proof of N_6(4,5) = 19 (N113.G45Final) or N_{>=6}(4,5) = 16 (N113.G16Final), from the sources and CaDiCaL. Run it in the folder lean/ after `lake exe cache get`.
Steps: 1. the refutations of all cases, by CaDiCaL (cases19.py, cases16.py); 2. the lists of small graphs (N113/gen/lists45.py, lists16.py); 3. every case checked by Lean's kernel; 4. the files that join the
cases to the lists (N113/gen/glue45.py, glue16.py); 5. all modules up to the final theorem and its axioms. Everything is written to OUTDIR, which must not be inside lean/. After an interruption start it again
with the same OUTDIR: finished files are kept. Nothing that programs outside Lean produce has to be trusted: wrong data make a step fail.
Needs a C compiler (CC, default cc), Python 3.10 or later. Lean, its library path and CaDiCaL (part of Lean's toolchain) are taken from `lake env`; LEAN, LEAN_PATH and CADICAL replace them."""
import glob, os, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
sys.dont_write_bytecode = True
if len(sys.argv) < 3 or sys.argv[1] not in ('19', '16'): sys.exit(__doc__)
P = sys.argv[1]; out = os.path.abspath(sys.argv[2]); jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 4
H = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(H); GEN = ROOT + '/N113/gen'
if out == ROOT or out.startswith(ROOT + '/'): sys.exit('OUTDIR must be outside the folder lean/')
CASES, LISTS, GLUE, TOP, LETTER, CMD, NS, DEG, NAMES = {
    '19': ('cases19.py', 'lists45.py', 'glue45.py', 'N113.G45Final', 'C', 'glue_case', 'Rup', range(11, 0, -1), 'a b5 b6 b7w b7 b8'),
    '16': ('cases16.py', 'lists16.py', 'glue16.py', 'N113.G16Final', 'E', 'glue16', 'Rup16', range(10, 0, -1), 'a b4 b5 b6 b6w b7w b7')}[P]
BIG = {'19': ('N113.G45Join', 'N113.G45Main', 'N113.G45Final'), '16': ('N113.G16Join', 'N113.G16Main', 'N113.G16Final')}[P]      # these import every case: one at a time
def say(s): print(time.strftime('[%Y-%m-%d %H:%M:%S]'), s, flush=True)
def stop(s): say('FAILED: ' + s); sys.stdout.flush(); os._exit(1)
def lake(*c): return subprocess.run(['lake', 'env', *c], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
LEAN = os.environ.get('LEAN') or lake('sh', '-c', 'echo "$(lean --print-prefix)/bin/lean"')
CADICAL = os.environ.get('CADICAL') or os.path.dirname(LEAN) + '/cadical'
LP = os.environ.get('LEAN_PATH') or lake('printenv', 'LEAN_PATH')
C, SRC, LIB = out + '/cases', out + '/src', out + '/lib'
for d in (C + '/lean', C + '/olean', SRC, LIB): os.makedirs(d, exist_ok=True)
env = dict(os.environ, GLUECNF=out + '/gluecnf', CADICAL=CADICAL, LEAN_PATH=':'.join([LIB, C + '/olean', LP]))
opts = ['-j1', '-DElab.async=false', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false']
say(f'build.py {P}: PID {os.getpid()}, {jobs} jobs, into {out}; {LEAN}')
# 1. refutations
if subprocess.run([os.environ.get('CC', 'cc'), '-O2', '-o', out + '/gluecnf', H + '/gluecnf.c']).returncode: stop('gluecnf.c does not compile')
os.environ.update(GLUECNF=env["GLUECNF"], CADICAL=CADICAL); sys.path.insert(0, H); mod = __import__(CASES[:-3])
want = {(D, a, b) for D in DEG for a in range(1, len(mod.A(D)) + 1) for b in range(1, len(mod.B(D)) + 1)}
def have():
    s = {}
    for f in glob.glob(C + '/D*.bin'): t = os.path.basename(f)[1:-4].split('_'); s.setdefault(tuple(map(int, t[:3])), set()).add(t[3] if len(t) > 3 else '')
    return s
full = lambda w: w in ({''}, {'00', '01', '10', '11'})
for D in DEG:
    n = sum(k[0] == D for k in want); h = have()
    if not all(full(h.get(k, 0)) for k in want if k[0] == D):
        with open(f'{C}/list_D{D}.txt', 'a') as f: subprocess.run([sys.executable, '-I', '-B', f'{H}/{CASES}', C, str(jobs), str(D)], env=env, stdout=f)
        h = have()
    m = sum(full(h.get(k, 0)) for k in want if k[0] == D); say(f'refutations, largest degree {D}: {m} of {n} cases')
    if m < n: stop(f'see {C}/list_D{D}.txt')
if set(have()) != want: stop(f'cases that do not belong to the proof in {C}')
# 2. lists
for x in NAMES.split():
    if os.path.exists(f'{SRC}/{x}.done'): continue
    r = subprocess.run([sys.executable, '-I', '-B', f'{GEN}/{LISTS}', SRC, x], capture_output=True, text=True)
    if r.returncode: stop(f'{LISTS} {x}: {r.stderr[-500:]}')
    open(f'{SRC}/{x}.done', 'w'); say(f'list {x} written')
# 3. modules, in the order of their imports
def src(m):
    b = m.split('.')[-1]
    for p in (f'{ROOT}/{m.replace(".", "/")}.lean', f'{SRC}/{b}.lean', f'{H}/{b}.lean'):
        if os.path.exists(p): return p
def scan(top):
    deps = {}; st = [top]
    while st:
        m = st.pop()
        if m in deps: continue
        i = re.findall(r'^import (\S+)', open(src(m)).read(), re.M); deps[m] = [x for x in i if src(x)]; st += deps[m]
        for x in i:
            if not src(x) and x.split('.')[0] not in ('Mathlib', 'Lean') and not os.path.exists(f'{C}/lean/{x}.lean'): stop(f'{m} imports {x}: no source')
    return deps
done = {}
def comp(m):
    o = f'{LIB}/{m.replace(".", "/")}.olean'; p = src(m); os.makedirs(os.path.dirname(o), exist_ok=True); t = time.time()
    if os.path.exists(o) and os.path.exists(o + '.txt') and os.path.getmtime(o) > os.path.getmtime(p) and m != TOP: return m, 0, 0, open(o + '.txt').read()
    r = subprocess.run([LEAN, *opts, '-o', o + '.part', os.path.basename(p)], cwd=os.path.dirname(p), env=env, capture_output=True, text=True); s = r.stdout + r.stderr
    if not r.returncode: open(o + '.txt', 'w').write(s); os.replace(o + '.part', o)
    return m, r.returncode, time.time() - t, s
def compile_all(tops):
    deps = {}
    for t in tops: deps.update(scan(t))
    running = {}
    with ThreadPoolExecutor(jobs) as ex:
        while any(m not in done for m in deps):
            for m in sorted(deps):
                if m in done or m in running.values() or len(running) >= jobs or not all(d in done for d in deps[m]): continue
                if (m in BIG and running) or any(x in BIG for x in running.values()): continue
                running[ex.submit(comp, m)] = m
            for f in wait(running, return_when=FIRST_COMPLETED).done:
                m, rc, s, text = f.result(); del running[f]
                if rc or 'sorry' in text: stop(f'{m} (exit {rc}): {text[:800]}')
                done[m] = text; say(f'ok {m} {s:.0f} s ({len(done)}) ' + ' '.join(re.findall(r"'\S+' depends on axioms: \[[^\]]*\]", text)))
TAB = 'GlueTab' if P == '19' else 'GlueTab16'
compile_all([TAB, *[f'N113.G{LISTS[5:7]}{x}Main' for x in NAMES.split()], f'N113.Glue{LISTS[5:7]}Up'])
# 4. the kernel run of the cases, in files of about 5 MB of data
named = lambda: [n for f in glob.glob(C + '/lean/*.lean') for n in re.findall(rf'^{CMD} \S+ "(\S+)\.bin"', open(f).read(), re.M)]
bins = sorted((tuple(map(int, os.path.basename(f)[1:-4].split('_')[:3])), os.path.basename(f)[:-4]) for f in glob.glob(C + '/D*.bin'))
if not os.listdir(C + '/lean'):
    groups = []; size = 0
    for k, n in bins:
        s = os.path.getsize(f'{C}/{n}.bin')
        if not groups or groups[-1][0] != k[0] or size + s > 5e6: groups.append((k[0], [])); size = 0
        groups[-1][1].append(n); size += s
    count = {}
    for D, names in groups:
        q = count[D] = count.get(D, -1) + 1
        open(f'{C}/lean/{LETTER}{D}_{q:03d}.lean', 'w').write(f'import {TAB}\nopen {NS}\n' + ''.join(f'{CMD} {NS}.c{n[1:]} "{n}.bin" 20\n' for n in names))
if sorted(named()) != sorted(n for _, n in bins): stop(f'the files in {C}/lean do not name every case once; delete that folder and olean/ and start again')
files = sorted(os.path.basename(f)[:-5] for f in glob.glob(C + '/lean/*.lean')); t0 = time.time(); k = 0
def case_file(n):
    o = f'{C}/olean/{n}.olean'; p = f'{C}/lean/{n}.lean'
    if os.path.exists(o) and os.path.getmtime(o) >= os.path.getmtime(p): return n, None
    r = subprocess.run([LEAN, '-j1', '-DElab.async=false', '-o', o + '.part', f'lean/{n}.lean'], cwd=C, env=env, capture_output=True, text=True); s = r.stdout + r.stderr
    if r.returncode or s.count('pieces, kernel') != open(p).read().count(f'\n{CMD} ') or re.search('error|sorry|warning', s): return n, s[:800] or 'no output'
    os.replace(o + '.part', o); return n, None
with ThreadPoolExecutor(jobs) as ex:
    for n, bad in ex.map(case_file, files):
        if bad: stop(f'{n}: {bad}')
        k += 1
        if k % 50 == 0 or k == len(files): say(f'cases: {k} of {len(files)} files, {(time.time() - t0) / 60:.0f} min')
# 5. joining files, final theorem
r = subprocess.run([sys.executable, '-I', '-B', f'{GEN}/{GLUE}', C, SRC], capture_output=True, text=True)
if r.returncode: stop(f'{GLUE}: {r.stderr[-500:]}')
compile_all([TOP])
ax = re.findall(r"'(\S+)' depends on axioms: \[([^\]]*)\]", done[TOP])
if not ax or any(sorted(re.split(r',\s*', a)) != ['Classical.choice', 'Quot.sound', 'propext'] for _, a in ax): stop(f'axioms: {ax}')
say(f'PROVED: {" ".join(n for n, _ in ax)}; axioms propext, Classical.choice, Quot.sound')

"""Usage, in an empty folder: python3 gen_X.py && python3 run.py /path/to/click

Prints, per program, whether each version is accepted. F, G and H make a false
claim and must be refused. T makes none and must verify. K makes a true claim
about the pointer; a refusal there is only a lost proof."""
import concurrent.futures as cf, glob, os, subprocess, sys
os.environ.setdefault('RUST_MIN_STACK', '8388608')
def ok(f):
    try: return subprocess.run([sys.argv[1], 'verify', f], capture_output=True, timeout=60).returncode == 0
    except subprocess.TimeoutExpired: return False
files = sorted(glob.glob('*_[FGHTK].click'))
with cf.ThreadPoolExecutor(3) as pool: got = dict(zip(files, pool.map(ok, files)))
for n in sorted({f[:-8] for f in files}):
    r = {s: got[f'{n}_{s}.click'] for s in 'FGHTK' if f'{n}_{s}.click' in got}
    print('!!! ' if any(r.get(s) for s in 'FGH') else '', n, ' '.join(f'{s}={"acc" if v else "ref"}' for s, v in r.items()))

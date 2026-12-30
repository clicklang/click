"""compare.py BASE_CLICK NEW_CLICK[,NEW_CLICK...] DIR...: programs whose verdict differs from BASE_CLICK.

Each argument is the path of a `click` build. Verdicts are kept in ./verdict-cache by build and
file contents, so an interrupted run resumes. Set RUST_MIN_STACK=8388608 for debug builds.
"""
import sys, re, glob, os, hashlib, subprocess
from concurrent.futures import ThreadPoolExecutor
CACHE = 'verdict-cache'
os.makedirs(CACHE, exist_ok=True)
base, news = sys.argv[1], sys.argv[2].split(',')
digest = {b: hashlib.md5(open(b, 'rb').read()).hexdigest()[:12] for b in [base, *news]}

def verdict(build, path):
    kept = f'{CACHE}/{digest[build]}{hashlib.md5(open(path, "rb").read()).hexdigest()}'
    if os.path.exists(kept):
        return open(kept).read()
    try:
        run = subprocess.run([os.path.abspath(build), 'verify', path], capture_output=True, text=True, timeout=200)
    except subprocess.TimeoutExpired:
        return 'TIME'
    text = 'OK' if run.returncode == 0 else re.sub(r'\S*\.md\S*', '', ' '.join((run.stderr + run.stdout).split()))[:260]
    open(kept + '.t', 'w').write(text)
    os.replace(kept + '.t', kept)
    return text

for d in sys.argv[3:]:
    files = sorted(glob.glob(d + '/*.md'))
    count = {n: {'LOST': 0, 'GAIN': 0} for n in news}
    accepted = 0
    with ThreadPoolExecutor(4) as pool:
        for path, seen in pool.map(lambda p: (p, [verdict(b, p) for b in [base, *news]]), files):
            accepted += seen[0] == 'OK'
            for n, text in zip(news, seen[1:]):
                if 'TIME' in (seen[0], text):
                    print('TIME', n, path, flush=True)
                elif (seen[0] == 'OK') != (text == 'OK'):
                    kind = 'LOST' if seen[0] == 'OK' else 'GAIN'
                    count[n][kind] += 1
                    print(kind, n, path, '|', text if kind == 'LOST' else seen[0], flush=True)
    print('SET', d, len(files), 'accepted by base', accepted, count, flush=True)

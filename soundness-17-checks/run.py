"""Verify each program of the given folders: run.py CLICK JOBS OUT.json FOLDER..."""
import json, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

click, jobs, out, folders = os.path.abspath(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4:]
os.environ["RUST_MIN_STACK"] = "33554432"


def verdict(path):
    folder, name = os.path.split(path)
    try:
        run = subprocess.run([click, "verify", name], cwd=folder, capture_output=True, text=True, timeout=120)
    except subprocess.TimeoutExpired:
        return "timeout"
    if run.returncode == 0:
        return "ok"
    lines = [line.strip() for line in (run.stdout + run.stderr).splitlines() if line.strip()]
    return " | ".join(lines[:6])[:420]


paths = [os.path.join(d, f) for d in folders for f in sorted(os.listdir(d)) if f.endswith(".click")]
with ThreadPoolExecutor(jobs) as pool:
    found = dict(zip(paths, pool.map(verdict, paths)))
json.dump(found, open(out, "w"), indent=0)
print(len(found), "programs,", sum(v == "ok" for v in found.values()), "verify")

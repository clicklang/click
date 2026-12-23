"""Verify every case under each option and compile the runnable ones.

    python3 run.py CLICK_BINARY OPTIONS [case,case]    e.g. run.py ../../target/debug/click MABCD

Work goes in a temporary directory. The C programs are the ones in cases.py
and routes.py; nothing else is compiled or run.
"""
import os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
import cases, routes

C = {**cases.C, **routes.C}
CLICK, OPTIONS = os.path.abspath(sys.argv[1]), sys.argv[2]
NAMES = sys.argv[3].split(",") if len(sys.argv) > 3 else list(C)
WORK = tempfile.mkdtemp()

def one(name):
    kind, row, source, sidecar, entry, flags = C[name]
    base = f"{WORK}/{name}"
    open(base + ".c", "w").write(source + "\n")
    open(base + ".click", "w").write(f'verifying "{name}.c";\n{sidecar}\n')
    verdicts = []
    for option in OPTIONS:
        run = subprocess.run([CLICK, "verify", base + ".click"], capture_output=True, text=True,
                             timeout=60, env={**os.environ, "CLICK_ADDR": option})
        text = run.stdout + run.stderr
        malformed = any(e in text for e in ("syntax error", "type error", "contract error"))
        verdicts.append("ok" if run.returncode == 0 else "ERR" if malformed else "no")
    outputs = []
    if entry:
        open(base + "_m.c", "w").write(
            f'#include <stdio.h>\n#include "{name}.c"\nint main(void){{printf("%d",{entry}());}}')
        for level in ("-O0", "-O1", "-O2"):
            subprocess.run(["gcc", "-w", level, "-fno-stack-protector", *flags.split(),
                            base + "_m.c", "-o", base + level], check=True)
            outputs.append(subprocess.run([base + level], capture_output=True, text=True).stdout)
    return f"{name:26}{kind:3}{row:26}" + "".join(f"{v:5}" for v in verdicts) + "/".join(outputs)

print(f"{'case':26}{'':3}{'row':26}" + "".join(f"{o:5}" for o in OPTIONS) + "gcc -O0/-O1/-O2")
with ThreadPoolExecutor(3) as pool:
    for line in pool.map(one, NAMES):
        print(line)

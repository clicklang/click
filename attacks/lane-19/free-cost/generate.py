#!/usr/bin/env python3
"""Writes the two `free` cost programs at any size.

  generate.py cells U        one free beside U held `cell` resources
  generate.py cells-raw U    the same with `owns *u` instead (cheap)
  generate.py open K         K frees while `l: R(n)` is open
  generate.py alone K        K frees with nothing else held (cheap)

Prints a Markdown fixture for `click verify FILE.md`. Work totals are the sum of the
`click timing: tactic ... work N` lines printed with CLICK_TIMINGS=1.
"""
import sys

kind, n = sys.argv[1], int(sys.argv[2])
cells = kind.startswith("cells")
frees = 1 if cells else n
b = [f"b{i}" for i in range(frees)]
u = [f"u{i}" for i in range(n)] if cells else []
opened = kind == "open"
c_args = (["struct vec *n"] if opened else []) + [f"int *{x}" for x in b + u]
k_args = (["struct vec* n"] if opened else []) + [f"int32* {x}" for x in b + u]
held = ["owns l: R(n);"] if opened else []
held += [f"owns *{x};" if kind == "cells-raw" else f"owns cell({x});" for x in u]
held += [f"consumes allocation({x}, 4); consumes {x}[0..1];" for x in b]
steps = "step(); " * frees
if opened:
    steps = f"unfold(l); {steps}fold(l); "
print(f"""```c filename=a.c
#include <stdlib.h>
struct vec {{ int *data; int len; int cap; }};
void f({', '.join(c_args)}) {{ {' '.join(f'free({x});' for x in b)} }}
```

```click
verifying "a.c";
resource R(p: struct vec*) {{ field cap: int32; owns *p; }}
resource cell(p: int32*) {{ owns *p; }}
void f({', '.join(k_args)}) {{
 {' '.join(held)}
}} by {{ {steps}step_until(function.exit); close(); }}
```

```expect
pass
```""")

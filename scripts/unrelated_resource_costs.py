#!/usr/bin/env python3
"""Work of each proof tactic beside more and more unrelated resources.

    unrelated_resource_costs.py CLICK [CLICK ...]

Each CLICK is a built `click` binary; the first is the baseline. The script
writes small programs to a temporary directory, runs `click profile` on them
and prints one row per tactic: its work beside 2, 8, 32 and 128 unrelated lists
for each binary. `GROWS` marks a row that grows by more than 8 units beyond the
baseline. `plain` lists own no allocation; `allocated` ones do; `cells` runs own
one int each instead of a list, `buffers` a resource holding a pointer cell, and
`arrays` one that also holds the two ints it points to. `give up` calls a
function that consumes what it is given; `give away` consumes a buffer.

Rows below one millisecond are not reported by `click profile` and show `-`.
"""
import pathlib, re, subprocess, sys, tempfile

SIZES = (2, 8, 32, 128)
RESOURCES = """spec enum Links { Nil, Cons(Links) }
resource list_at(p: struct node*) {
    field model: Links;
    match model {
        Links::Nil => { fact p == 0; },
        Links::Cons(rest_model) => {
%s            owns *p;
            owns rest: list_at(p->next);
            fact p != 0;
            fact rest.model == rest_model;
        },
    }
}
resource cell(p: int32*) { owns *p; }
resource buf(q: int32**) { owns *q; }
resource arr(q: int32**) { owns *q; owns (*q)[0..2]; }
"""
# name: (C prototypes, Click externs, C body, contract clauses, proof)
PROGRAMS = {
    "store": ("", "", "*a = 1;\n *a = 2;", "owns *a;", "step();\nstep();"),
    "call": (
        "void touch(int *a);",
        "extern void touch(int32* a) { owns *a; }",
        "touch(a);\n touch(a);", "owns *a;", "step(touch);\nstep(touch);",
    ),
    "give up": (
        "void drop(struct node *p);",
        "extern void drop(struct node* p) { consumes x: list_at(p); }",
        "drop(q);\n drop(r);",
        "consumes xq: list_at(q);\nconsumes xr: list_at(r);",
        "step(drop, { x: xq });\nstep(drop, { x: xr });",
    ),
    "give away": (
        "void release(int **p);",
        "extern void release(int32** p) { consumes buf(p); }",
        "release(d);\n release(e);",
        "consumes buf(d);\nconsumes buf(e);",
        "step(release);\nstep(release);",
    ),
    "branch": (
        "", "", "if (k < 3) { *a = 1; } else { *a = 2; }\n *a = 3;", "owns *a;",
        "branch {\ntrue => { step(); },\nfalse => { step(); }\n}\nstep();",
    ),
    "loop": (
        "", "", "int i = 0;\n while (i < 3) { *a = i; i = i + 1; }\n *a = 4;", "owns *a;",
        "step();\nstep();\nloop {\ninvariant 0 <= i; invariant i <= 3; owns *a; decreases 3 - i;\n"
        "initialize by close();\nmaintain by {\nstep();\nstep();\nclose();\n}\n}\nstep();",
    ),
    "fold": (
        "", "", "*a = 1;\n *a = 2;", "owns cell(a);",
        "unfold(cell(a));\nstep();\nfold(cell(a));\nunfold(cell(a));\nstep();\nfold(cell(a));",
    ),
}
ROW = re.compile(r"(\d+) units\s+\S*t\.click(?::(\d+):\d+)?.*?(?:t\.click:\d+:\d+|program\.termination)\s+(.*?)\s+statement")


def write(directory, program, unrelated, kind):
    allocated = kind == "allocated"
    prototypes, externs, body, clauses, proof = PROGRAMS[program]
    c = "".join(f", struct node *p{i}" for i in range(unrelated))
    click = c.replace("struct node *", "struct node* ")
    owns = "".join(f"owns x{i}: list_at(p{i});\n" for i in range(unrelated))
    if kind == "cells":
        c = c.replace("struct node *", "int *")
        click = click.replace("struct node* ", "int32* ")
        owns = "".join(f"owns *p{i};\n" for i in range(unrelated))
    if kind in ("buffers", "arrays"):
        name = {"buffers": "buf", "arrays": "arr"}[kind]
        c = c.replace("struct node *", "int **")
        click = click.replace("struct node* ", "int32** ")
        owns = "".join(f"owns {name}(p{i});\n" for i in range(unrelated))
    allocation = "            owns allocation(p, sizeof(struct node));\n" if allocated else ""
    (directory / "t.c").write_text(
        "struct node { struct node *next; int v; };\n" + prototypes
        + f"\nvoid f(int *a, int k, struct node *q, struct node *r, int **d, int **e{c}) {{ {body} }}\n"
    )
    head = (
        'verifying "t.c";\n' + RESOURCES % allocation + externs
        + f"\nvoid f(int32* a, int32 k, struct node* q, struct node* r, int32** d, int32** e{click}) {{\n{clauses}\n{owns}}} by {{\n"
    )
    (directory / "t.click").write_text(head + proof + "\nstep_until(function.exit);\nclose();\n}\n")
    return head.count("\n")


def measure(click, directory, offset):
    source = str(directory / "t.click")
    run = subprocess.run(
        [click, "profile", "--threshold", "1ms", "--top", "40", source], capture_output=True, text=True
    )
    rows = {}
    for match in ROW.finditer(run.stdout.split("TIME ACCOUNTING")[0]):
        line = f"line {int(match[2]) - offset:2}" if match[2] else "       "
        key = f"{line} {match[3]}"
        rows[key] = rows.get(key, 0) + int(match[1])
    if not rows:
        sys.exit(f"{click} reported nothing for {source}:\n{run.stdout[-800:]}{run.stderr[-800:]}")
    return rows


def main():
    clicks = [str(pathlib.Path(click).resolve()) for click in sys.argv[1:]]
    if not clicks:
        sys.exit(__doc__)
    for program in PROGRAMS:
        for kind in ("plain", "allocated", "cells", "buffers", "arrays"):
            table = {}
            for size in SIZES:
                with tempfile.TemporaryDirectory() as name:
                    directory = pathlib.Path(name)
                    offset = write(directory, program, size, kind)
                    for click in range(len(clicks)):
                        for key, work in measure(clicks[click], directory, offset).items():
                            table.setdefault(key, {})[click, size] = work
            print(f"{program}, {kind}")
            for key in sorted(table):
                rows = [[table[key].get((click, size)) for size in SIZES] for click in range(len(clicks))]
                growth = [row[-1] - row[0] if None not in row else None for row in rows]
                worse = growth[0] is not None and any(g is not None and g > growth[0] + 8 for g in growth[1:])
                cells = " | ".join(" ".join(f"{'-' if work is None else work:>7}" for work in row) for row in rows)
                print(f"  {key:24} {cells}{'  GROWS' if worse else ''}")


main()

# Lane 29: attack programs from the soundness hunt, 2026-12-23

Test programs written to get a false claim past `click verify`, with a true
control for most. Kept for rerunning against later fixes. Not part of Click's
tests, and not meant to be merged.

## Contents

- `p3/gen_*.py`: the generators, named after the pull request or branch they
  attack (`gen_7722r.py` makes random programs and takes the truth from gcc).
  They write folders beside themselves.
- `p3/*.sh`: runners. `scripts/`: builders and list runners, and the lists of
  true programs compared between builds (`tu.txt`, `ok5.txt`) with results
  (`ok5.out`, `lost.out`, `lostb.out`: program, exit code on the older build,
  exit code on the newer one).
- `pairs.tar.xz`: every program already generated, one folder each, and each
  set's last results in `out`.
- `type-parameter-store/`: the reproduction of the store through `&mut T`.
  Pull request 7861 fixed it on master.
- `small-crash-fixes.patch`: three commits for `git am` on master 49447312,
  each fixing a `click verify` crash and adding its test: a byte of a value of
  unknown size, a scalar global's address, and `let` of a returned struct.
- `bool-read-rule.patch`: the `_Bool` read rule (row 139), one commit. Base
  commit 23ad8152; apply with `git am`. It replaces the older version in this
  branch's own sources. Its results are in the PR text.
- `p7/{x,y}.py`: the rule's Rust cases. `p10/cpp.py`: its C++ cases.
- `global-byte-names.patch`: names a non-static global's bytes in proofs, which
  the rule needs. Base commit f4a36288b0, the head of PR #7918; apply with
  `git am`. `p11/gen.py` holds its cases.
- `p13/results-7b1901ed.txt` adds the follow-up head 7b1901ed (`u21`), with the `_w`, `_x`, `_y` and `T_r` programs on
  compared addresses; `p13/cost.py` times long chains of equal pointers.
- `p13/t.py` (`N_`: correct programs, in `results-correct.txt`): reads of a global after a call took it (row 327). `results.txt`
  compares master f99c31e0 (`mt`) with the fix at fd2b537c (`t21`). `K_` is a
  known open shape, `L_` a correct program known to be refused.
- `bool-read-rule-pr.md`: title and body for its pull request.
- `p8/b.py`: programs that put a bad byte in a `_Bool` by a copy, a wrapper or
  a byte write. Run `python3 b.py <old>,<new> [regex]`.
- `p7/{s,t,u,w}.py`: attacks on the Rust layout branch at 44c138a1ca (rows
  281 and 311). Run `BIN=<name> python3 s.py [regex]`; `t.py`'s `F_adj*` and
  `F_sep*` cases follow from Click giving each local its own block, as on master.
- `p7/*.py`: probes for value sizes and library-typed fields. Run
  `BIN=<name> python3 X.py [regex]`; `cpp.py` and `cpp2.py` take binary names.
  `m.py` is refused at import on every build so far. `F_onesep` and `F_theorem`
  verify and are not false claims about a program.

`F_<name>` claims something false and must be refused. `T_<name>` is true and
should verify. **Labels are not all right:** some early sets hold mistakes of
mine, so check a surprising result by hand. `7659c/T_imp` is really false.
Many `F_` programs fail for an unrelated reason on every build and show nothing;
compare with an older build before counting a refusal.

## Running

The scripts have an absolute scratch path, `S=/tmp/claude-0/s/559362094638/scratchpad`.
Replace it in every script and generator with a folder of your own, then:

    mkdir -p $S/bin $S/p3
    cp p3/* $S/p3/ && cp scripts/* $S/
    tar -xJf pairs.tar.xz -C $S/p3
    cp <click built from the change> $S/bin/click-new
    cp <click built without it>      $S/bin/click-old
    cd $S/p3
    bash par3.sh new 7722w old       # C sets: writes 7722w/out
    grep '^F.*pr=0' 7722w/out        # false claims accepted
    grep '^T.*base=0 pr=1' 7722w/out # true claims lost
    bash rsx.sh 7737r old new        # Rust sets; needs Charon, path inside
    bash cx9.sh 7750x new <exporter> # C++ sets; also compiles and runs them
    bash crun.sh 7722a               # gcc and clang results of f()

`par3.sh` stops each program after 40 s and counts it as refused (124). The
random generator needs `ASAN_OPTIONS=detect_leaks=0`.

## Main sets of the last day

| Set | Attacks |
|---|---|
| `7722a`, `7722d`, `7722v`, `7722w` | #7722, locals written through unknown pointers |
| `7737`, `7737b`, `7737r` | #7737, loop exits and hidden Rust parameters |
| `l8b`, `l8c` | #7746, memory a call hands back |
| `l25`, `l25b` to `l25f` | #7754, views at loops, folds and joins (`l25/F_fnest` is row 83) |
| `7752`, `7752b`, `7752c`, `7752e` | #7752, imported contracts (`p.click` imports `a.click`) |
| `7752f` | #7752, true imports only: targets, modes and project files (columns in `out` differ) |
| `7750`, `7750r`, `7750x`, `7750y` | #7750, generic element sizes |
| `7687/F_ulb`, `7687/F_ulbo` | an address saved as an integer before `realloc` |
- `bool-choice-rewrite.patch`: fix, on master 86c7faf888, for the internal error
  on a `_Bool` result with a known byte. The gate passes, and the lowering and
  expansion audits of the Boolean mdtests show nothing master does not.

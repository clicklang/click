# True separation proofs that were lost

Programs whose `separate(...)` and `contains(...)` claims are true, checked to
find verifier changes that refuse correct proofs. Master f077413964 accepts all
of them.

- `mdtests/`: the smallest lost programs, one per shape, expecting `pass`. They
  are kept out of the repository's `mdtests/` because master 7cd2653e01 refuses
  three of them. Move them once they pass.
- `programs/`: hand-written programs, such as a vector push and a fill loop.
  `repaired/` has the same programs with one claim proved earlier or naming the
  entry state.
- `generators/`: `gen.py`, `gen2.py` and `gen3.py` write the generated programs
  into `g/`, `g2/` and `g3/` below the current directory. `red.py` writes the
  reduced ones. `run.py CLICK DIR OUT.tsv [JOBS]` verifies a directory.
- `verdicts.tsv`: each program on master 7cd2653e01 and on lane 17's patch from
  103def403f, rebuilt on that master.

A few generated programs are refused by every version, for example because a
`views` clause needs its own separation, and are not in `verdicts.tsv`.

The ten `*__callret__freshz` programs are not lost proofs. They carry a claim
about a cell nobody owns over a call that owns the resource. The callee may
change what the resource covers, so refusing them is right.

`gen4.py` writes `g4/`: writes while a resource is open. Programs ending in
`__FALSE` move what the resource covers and must be refused. Each has an `__ok`
twin without the claim, which must verify. The `vec__with_elem__*` and
`vec__with_mix__*` programs are refused by every version, for a reason
unrelated to separation.

`gen5.py` writes `g5/`: early returns, nested loops, calls, two resources open
at once and swap-remove, with the same `__FALSE` and `__ok` twins. The master
before #7927 (bea389dc71) refuses 23 of its true programs, most of them
because the proof needs more than this generator writes.

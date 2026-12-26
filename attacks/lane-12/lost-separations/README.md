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

`gen9.py SEED COUNT` writes `g9/`: random programs that open, nest, write
through and trade the buffers of two resources, with claims about the present
or an earlier point. The generator tracks which buffer each resource holds, so
it knows whether each claim is true (`__T…`) or false (`__F…`); `__base` is the
program without the claim. Seeds measured: `9 450` and `77 600`.

`open-order/` holds the smallest programs for the true claims that the repaired
row 313 series (tree 96386c8fb9) newly refuses, each with a repair:

- `A_empty`: a resource with fields opened and closed without a write inside,
  then a claim about its buffer. Repair `A_inside`: claim it inside the opening.
- `N_orig`: two resources open at once, then a claim naming one of them at an
  earlier point. Repair `N_np`: claim the present pair first.
- `later_pl`: a buffer write, the present pair, then an unrelated equality.
  Repair `later_before_pl`: claim the pair before the write.

`RESULTS.md` has the counts for the final row 313 series and every lost claim with
its repair; `repaired-random/` holds the repaired `gen9.py` programs.

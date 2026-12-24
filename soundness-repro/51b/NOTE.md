Lane 26, 2026-12-24: b.c/b.click verify on #7816's head 6de34e02 merged with master, although f returns 1. Refused on master 62cc6129 (at `bound`). Master does accept this alone (distance 1.6*10^19 bytes, wrong against compilers; no `false` found from it there):

theorem wide(p: int32*, a: int64, b: int64) { requires p != 0; requires a == 2000000000000000000i64; requires b == -2000000000000000000i64; ensures defined((p + a) - (p + b)) by { close(); } ensures ((p + a) - (p + b)) == 4000000000000000000i64 by { close(); } }

Not re-run by the coordinator.

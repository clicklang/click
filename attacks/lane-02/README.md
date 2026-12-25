# Lane 2 attack programs

Programs and generators from the soundness hunt. They compare several `click`
binaries on the same input. This is an archive: nothing here is part of the gate,
and it should not go into a pull request. Do not run it on untrusted input.

## Setup

Make a work directory and point `LANE02` at it:

    export LANE02=/path/to/work
    ln -s <repo>/attacks/lane-02 $LANE02/combo
    mkdir $LANE02/bin        # one release build of `click` per version, any names
    ln -s <repo> $LANE02/all # needed by cpp/mk.py and bis2.sh only

Copy this directory instead of linking it if you want generated files kept out of
the checkout: runs write to `combo/w`, `combo/fz2`, `combo/fz3` and `combo/min`,
and `cpp/mk.py` writes to the current directory.

`bis2.sh` checks out commits in `$LANE02/all` and builds there. Give it a
throwaway worktree, never the shared checkout.

## Sets

| Files | What they check | How to run (from `$LANE02/combo`) |
| --- | --- | --- |
| `cases/a.txt` to `cases/u.txt`, `x`, `y` | Hand-written programs: calls that take, fill or hand back memory, globals, folded resources, separation | `./run.py cases/a.txt <bin> <bin>` |
| `cases/s.txt` | The lost correct programs A to E | same |
| `cases/F.txt`, `cases/f7.txt` | Lost correct program F and its variants | same |
| `cases/cde.txt` | Variants of C and D, with false controls | same |
| `cases/l5.txt` | Attacks on keeping values across a call that fills a buffer | same |
| `fuzz2.py`, `fuzz3.py` | Random programs with a known answer | `python3 fuzz3.py <first seed> <end seed> <bin> <bin>` |
| `chk.py` | Whether each false claim accepted by a random run reads a global | `python3 chk.py fuzz3 reports/fz7.txt fz3 [hid]` |
| `min2.py` | Shrinks one random program | `python3 min2.py <seed> <refusing bin> <accepting bin>` |
| `cpp/mk.py` | C++ generic contracts, made from fixtures at commit e15772ec61, which must be in the checkout | `python3 cpp/mk.py <bin>` |
| `reports/` | Output of the random runs below | |
| `older/` | C and Click sources from this lane's earlier tasks. Not sorted, no recorded verdicts | by hand |

In a case file, `## name T` is a program that should verify and `## name F` a false
claim that should be refused. `run.py` marks `FALSE ACCEPTED` and `refused true` for
the first binary; environment variable `K` filters names by regular expression. The
labels are by hand, and one is wrong: `tg_mf_only` in `y.txt` is a true claim marked F.
A `T` program can also be refused by every version, because of a limit on master or a
proof script that miscounts its steps, so compare with master before calling it a loss.

`fuzz2.py` wrongly labels some separation claims false when a `with` writes the value
already there. `fuzz3.py` fixes that. In the reports, `[0, 1]` is the exit code of each
binary in order.

## Last verdicts (25 December 2026)

Master is 7cd2653e01.

| Version | Result |
| --- | --- |
| Combination e15772ec61 (`fz2`, `fz3`) | False programs accepted are all reads of a global behind a pointer that a resource chooses with `let`, a gap #7956 lists. Loses A to F. `fz3` was stopped before its end, so it has no summary, and its 4 `CRASH` lines were killed runs that finished normally when repeated |
| #7956 at 8bfeae75a7 (`fz7`, seeds 60000 to 62999) | Nothing false accepted that master refuses; stops 43 of the 49 false claims master accepts. Loses only E, by hand-written program; none of 1,018 random ones |
| Lane 5 at 3106123191 alone (`fz5a`) | A, B and D verify, nothing lost. The 36 false claims accepted all read a global after a call took it |
| Lane 5 at 3106123191 merged into the combination (`fz6`) | 4 false accepted, all the `let` gap. One correct program lost, which is C. C++ generics: 14 of 14 true accepted, 21 of 21 false refused |
| #7907 at 35e395b245 alone | Loses F; master 86e7443cde accepts it |

Not run: lane 5's later commits, #7907 at fe0938d349 (lane 23 reports F is repaired
there), and the newest versions of all of these together.

Still accepted by master: `cases/a.txt`, `c.txt`, `d.txt` and `e.txt` hold false programs
that read memory already handed to a call while `with (r)` is open. Lane 17 has the fix.

# Accept more proofs that open one of a symbolic count

After the counted-resource fix, a body is shown only where the count is known to be positive. Two correct kinds of proof were then refused. This accepts them again; it makes no count positive that was not.

**A unit put back beside the rest.** A proof that opens one of `k` units and folds it again holds `k - 1` beside `1`. Asking for `k of R(p)` or giving it up joined separate units only when the total was a constant. Both now use the family's exact sum. Where a proof is left out, the end folds the one unit a step opened, so a read inside `if (k > 0)` needs no written proof for an ordinary resource.

**`observe` on an `authorized` member.** `observe(k of R(p))` stated only the count, and needed `authority(R(p))`. With `k` proved positive it now also shows the body, as function entry already does. The total still needs the authority. Where `k` may be zero and there is no authority, it is refused as before.

`docs/concepts/resources.md` says the second in one sentence.

## Design check

- Part: checking of held resources and of `observe` (fast); the implicit closer (slow)
- Why this part: both are single checked resource operations; only the omitted-proof case is search
- Fast: a held count is one lookup by the resource, taken only when that resource has exactly two entries, and one exact sum. Consumption sums the candidates already selected by key, one step each, as it did before. `observe` asks once whether the count is positive and once whether the declared body holds anything. No new scan and no new scaling test
- Slow: the end of an omitted proof makes one exact lookup of "the count less one" and folds one unit; expansion writes that `fold`, which can also be written by hand
- Fact-stable: no lowering changes; the audit comparison is below
- Failure: unchanged messages, such as `count observation lacks member ownership or count authority`

## Tests

New: a kernel test that `k - 1` beside `1` is `k` and that `k - 1` alone, or beside `2`, is not; and three mdtests, `a_unit_opened_and_folded_restores_its_symbolic_count.md`, `observing_an_authorized_member_held_at_least_once_shows_its_body.md` and `observing_an_authorized_count_that_may_be_zero_shows_no_body_rejected.md`.

Run on this commit, merged with master 6534df660e:

- `scripts/check.sh`: exit 0, 11,480 and 5 tests pass. On a four-core machine it warned that it went over ten minutes.
- `cargo clippy --all-targets -- -D warnings`: clean.
- `scripts/audit.sh fact-stability mdtests`: the same `differs` and `refused` lines as master.
- Nine generated sets against master: 29 correct counted-resource programs verify again and none is lost. No false claim is newly accepted.

Not run: the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8

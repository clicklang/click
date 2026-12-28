# Show a resource's memory only when it is held at least once

Function entry treated `owns k of R(p)`, or a view of a wrapper that holds it, as if R were held, even with `k` zero or unknown. It granted a view of the body's memory, named its cells as written, and counted `p` as pointing to a live object. A function could then read out of bounds, read unwritten memory, or prove a wrong value.

Each of these now needs `k` proved positive, as writes, body facts, loop heads and call returns already did.

**Programs that stop verifying** (none is in the repository):
- C that tests the count and then reads, with no written proof: `if (k > 0) return *p;`. Write `if (k > 0) { observe(k of R(p)); ... }` in the proof. For an `authorized` resource there is no way round yet.
- A requirement that implies `k >= 1` only by arithmetic or cases, such as `k == m + 1`. Add `requires k >= 1`.
- Two counts of one resource whose sum is positive, such as `owns k of R(p); owns j of R(p);` with `k + j == 1`.
- Rust `fn f(p: &i32, k: i32)` that reads `*p` holding only `owns k of cell(p)`, k unknown. Add `views *p`.
- `p + 1` through a viewed wrapper whose body states `1 <= *n` for the count. Observe the wrapper and its child.

```text
Design check
- Part: contract entry, opening a viewed body, and the live-pointer check (fast)
- Why this part: entry is where the view and the named cells are granted
- Fast: one quantity check per resource entry already visits, by exact lookup and atomic decision (`stored_quantity_is_positive`); no new scan. No new scaling test
- Slow: none
- Fact-stable: `k > 0` only decides whether a view is granted. The fact-stability audit over all mdtests reports 0 failures and the same tracked counts as master
- Failure: "missing resource fact `views p[0]`"
```

Testing: `scripts/check.sh` passed before the latest merge with master. All 3,204 mdtests, examples and docs files that mention a resource are accepted or refused as before. More than 28,000 generated programs: no false one accepted. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8

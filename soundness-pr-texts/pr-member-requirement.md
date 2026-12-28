# Show a member address of a displaced call argument

Design check
- Part: raising a call's requirement for the implicit closer (slow)
- Why this part: the kernel already proves the fact; only its written form was wrong
- Fast: unchanged
- Slow: no new search. One walk over the callee's clause, which already happened for `defined(p + i)`. Expansion writes the claim with the argument's bounds kept, and replays
- Fact-stable: no lowering or evaluation change
- Failure: names the unproved `defined(...)` claim

Click refused correct calls such as `field(q + 1)`, where `field` requires `defined(&q->c)` and the caller holds `q[0..2]`, with an internal error: "Click could not express the requirement for implicit proof search". #7886 introduced this; the version before it accepts the call.

**Cause.** A call's requirement is written as the callee's clause with the caller's arguments put in. The front end lowers `q + 1` for a struct pointer to a byte sum. Written out, `q as (uint8 *)` means the byte view of the whole allocation, so the clause claimed something about other bounds and did not match. Clauses with `defined(p + i)` already keep the argument's own bounds. Clauses that claim a member's address did not.

**Fix.** `defined(&p->f)`, and `defined(p->a)` for an array member, now keep the argument's bounds in the same way (`claims_a_place` in `smart_closures.rs`). The kernel, lowering and the requirement itself are unchanged, and the written form is still accepted only if it lowers to that requirement.

**Now accepted:** `q + 1`, `q + i`, `q + i + 1`, `q - 1`, `x->p + 1`, array and struct members, and `q + i` in a loop. **Still refused, now naming the unproved claim:** an element past the ones held.

**Tests.** Two new mdtests: `a_call_shows_a_member_address_of_a_displaced_argument.md` (must pass) and `a_call_does_not_show_a_member_address_past_the_held_elements.md` (must fail). The local gate passes on master 89046a7d9c (11,441 and 5 tests). Clippy was clean on the same change over 11bbb1953e. Each proof in the passing test expands and replays. An earlier build of the same change on a430638ab4 changed no other `mdtests/*.md` verdict. Not run: the Rust import suite, which CI runs, and nightly.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8

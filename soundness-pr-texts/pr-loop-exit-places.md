# Return every declaring loop's resources on exit, or refuse it

Design check
- Part: resource checking at a loop's exit (fast)
- Why this part: every loop with an `owns` clause gives its resources back to the function that contains it.
- Fast: each changed piece is looked up by its exact fact, then by the memory-boundary index. Scaling test `divided_range_frame_restoration_does_not_visit_unrelated_owners`, at 4, 16, 64 and 256 unrelated owners.
- Slow: no search is added.
- Fact-stable: lowering is not touched.
- Failure: "what the loop leaves cannot be returned to the resources held outside it", followed by the separation that was needed.

The problem. A loop's `owns` clause takes memory from the function for as long as the loop runs. On exit, Click gives back what the loop still holds. Two ordinary cases did not match exactly, and Click then kept only the loop's own resources, without saying so:
- The function holds `p[0..6]`, the loop declares `p[0..4]`, and a call in the loop hands part of it back unwritten.
- The loop gives some memory away and leaves with `break`.
After that the function could no longer write other memory it owned, and a later loop could stop with the panic "missing resource registration at memory input admission". No case was found where the function ended up holding more than it should.

The change
- The exit takes the declared range out of a larger or divided one.
- A returned piece is checked only against memory the loop withheld. Everything else it is returned with was held beside it in the loop.
- If a piece still cannot be placed, the loop is refused with a message. The silent fallback is gone.

Still refused. A loop that opens a resource without fields, such as `resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }`, changes `*n`, and leaves it open, while the function holds another pointer `q`. Master refuses this too, but later, at the write to `q`. The new message names a separation, and stating it in the contract does not help yet. `mdtests/a_loop_exit_that_cannot_be_placed_is_refused_at_the_loop.md` records it.

Order. This should land after the unwritten-bytes change (PR number to be added once it exists). Some programs that pass unwritten bytes to a `fold` were refused only because of the bug fixed here. Without that change, they would start to verify.

Tests
- Four mdtests, one unit test and one scaling test.
- `scripts/check.sh` passes (11,430 tests plus fixtures), and Clippy passes.
- Of 15,222 generated loop programs, 45 newly verify and none is lost.
- The fact-stability audit over `mdtests` is the same as master's, with no failure.
- The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8

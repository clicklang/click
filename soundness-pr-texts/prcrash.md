Each of these programs made `click verify` panic; each now gets a normal verdict and has its own test.

- **A failed claim about one byte of a value of unknown size**, such as a C++ template's `T` field: the failure report divided by the field's size, or asked for the byte offset of a field that has none.
- **A requirement on a scalar global's bytes**, such as `((&count) as (uint8*))[0] <= 1u8`: debug builds could not type `&count` before the entry state bound the global.
- **A clause that names a returned struct with `let`**, such as `ensures let z = result; z.a == 1;`: debug builds typed `result` differently in two places.

None of the three lets a false claim through.

**Checks**
- `scripts/check.sh` passed on these three commits on an earlier master; they apply to the current one unchanged.
- All the new tests panic on a debug build of master without the fixes and give the expected result with them.
- Clippy passes, with one lint allowed that already fails on master in `src/scaling_tests/kernel/tests/execution_tests.rs`.
- Not run: the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8

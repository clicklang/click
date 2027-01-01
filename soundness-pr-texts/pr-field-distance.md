# Take a field pointer's element size from its declared type in Click text

`if (a->end - a->begin > 2)` on two pointer fields was refused with "could not retain the checked C branch condition form ... a pointer operation has no known pointee type", even where the contract states `defined(a->end - a->begin)`. A branch keeps its condition as a Click proposition and lowers it again. That lowering takes the element size from the operands, and a memory read was not among the expressions that state one. One such operand was fine, since the other gave the size; two were not. `have a->end - a->begin == ...` and a proof `if` on the difference failed the same way.

A read, a cast and a subobject now give the pointee size of their declared type, as they do in a C expression (`program_expression_pointee_type`). The distance requirement itself is unchanged: without it the condition is still refused.

Not covered: the difference of two `struct P *` is still refused in C execution, for plain locals too.

## Design check
- Part: lowering (fast)
- Why this part: every proposition that subtracts two pointers needs their element size while it is lowered
- Fast: no index and no scan. It reads the declared type on the expression itself and follows the operand expression as the function did before. No new scaling test
- Slow: unchanged
- Fact-stable: reads no facts. The fact-stability audit has 0 failures
- Failure: where no operand states a pointee type, still "a pointer operation has no known pointee type"

## Tests
One mdtest with `int *`, `unsigned char *` and `int **` fields, in an `if`, after `&&`, under `!`, and in a `have`; its expansion replays. Ran the library tests with the gate features, Clippy, the docs checks, all examples, and the fact-stability and raise-lower audits. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8

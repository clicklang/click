# Ask a formed pointer's own ranges before every parameter's

Forming `p + i` looks for a held range that contains the result, and it asked every range in the pointer's block. All pointer parameters share one block, so closing a proof that holds n resources with a member such as `owns tok(p[1])` took about n * n tests and ran out of budget at 33 resources. C that writes through each of n parameters had the same cost. The ranges at the pointer's own base are now asked first, by index, and the rest only if none of them contains it.

Work units with 4 / 16 / 64 extra pointer parameters, before and after:
- `unfold`: 4,201 / 14,407 / out of budget, now 829 / 907 / 1,196
- `close()` with each box holding `tok(p[1])`: 35,659 / 402,120 / out of budget, now 9,390 / 35,675 / 182,926
- C that writes through every parameter: 37,176 / 449,962 / out of budget, now 5,313 / 18,955 / 74,209
- C with one `p + 1` beside the other parameters: 5 units more each

Instruction counts on eight ordinary examples: -0.13% to +0.12% each, -0.04% in total.

Design check
- Part: pointer formation, reading held ranges (fast)
- Why this part: every `p + i` a proof or the C forms goes through it
- Fast: `memory_by_base`, keyed by the operand's address and by its object's base; test `a_formed_pointer_does_not_ask_every_parameters_range` at 4, 16 and 64 parameters. The existing scan of the pointer's block remains for a pointer that none of those ranges contains
- Slow: not touched
- Fact-stable: reads the same ranges and facts as before, in another order. One containing range already settled the answer, and the other outcomes don't depend on order
- Failure: unchanged

`scripts/check.sh` and Clippy passed before the latest merge with master. The nightly suite was not run; the expansion audit was run only up to its 10-minute limit.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8

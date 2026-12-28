# Keep a separation only while its resource covers the same memory

Design check
- Part: checking `separate` and `contains` facts about held resources (fast); closing a goal by a held fact (fast); following `contains` facts in `close()` (slow)
- Why this part: each step decides which facts about a held resource are still true.
- Fast: a record, by resource occurrence, of the state since which each held resource has covered the same bytes. A step updates it from what the step changed. Reopening is looked up by the resource's name and arguments; comparing a body costs that body. Scaling tests grow unrelated owners, open scopes and lists, including `a_scope_restarts_only_the_member_it_opened`, `comparing_an_opened_body_costs_the_body_alone` and `a_functions_first_call_does_not_read_the_lists_it_leaves_alone`.
- Slow: `close()` follows at most 64 assumed `contains` facts from a resource. The written form is `contains_trans` in `library/separation.click`.
- Fact-stable: a resource is described at the state its record names, which depends on the program state and what is held, not on known facts.
- Failure: the goal is refused as not established, as for any unproved separation.

A resource such as `buffer(p)` can cover different memory after a write to its length or pointer. Click could carry `separate(buffer(p), memory(a[2]))` across such a change, and then prove false claims, because the grown buffer might own `a[2]`. The same happened through a `with` block, a loop, a branch, a nested resource, and a call that opened the resource.

Click now records since when each held resource has covered the same bytes, and a fact about it lasts only that long. A write to other memory keeps the fact. So does a `with` block or refold that gives back the same bytes, or fewer. While a `with` block is open, the resource and its exposed body are treated as the same memory, not as two owners.

At a function's exit, `close()` now also finds a claimed cell inside a larger range the function holds, as `have` already did.

Some correct proofs now need the separation stated earlier with a `have`. In a set of 283 correct programs written to exercise this rule, 15 are refused until it is.

Full gate, before the latest merge with master: 11,386 tests passed. That merge conflicted only where this change and #8115 each add scaling tests; both are kept. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8

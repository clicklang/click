# Scaling

Soundness: not soundness. This is verifier performance. Every derivation the
steps below perform is kernel-checked today; the problem is that their work
grows with state the step does not touch, so a function with N objects costs
O(N²) to verify. It looks fine at small N and then exhausts budgets.

## Goal

Stamp out every quadratic scaling problem we can find in simple checking.
The contract is in [Verification Efficiency](../docs/internals/verification-efficiency.md):
a simple step's work is bounded by its selected operation, its explicit
inputs, indexed lookups and the proof-state delta, up to logarithmic factors.
A step that scans the whole state, re-derives something from the whole state,
or walks a collection that grows with the proof's history violates it, even
when each scan is cheap.

Fix the underlying representation rather than adding a cache or a skip in
front of a scan that stays linear. A fix is done when a deterministic
regression over several sizes shows the step flat.

## Reproduce the remaining growth

```sh
cargo build --profile profiling --bin click
python3 scripts/step-scaling-hunt.py --sizes 4,8,16,32,64,128
python3 scripts/step-scaling-hunt.py heap_objects branches --steps --sizes 8,32,64,128
```

The hunt reports deterministic work for the generated caller. Use
`--steps` to separate repeated operations from a final return that ends N
locals. The script prints the generated directory so a failing proof can be
replayed. Twelve of thirteen shapes verified through 128 in the audit.
Verification alone does not establish the work bound.

| Operation | N = 8 | 32 | 64 | 128 |
| --- | ---: | ---: | ---: | ---: |
| `aliases` sum assignment | 26,566 | 259,750 | over budget | untested |
| `heap_objects` first release | 502 | 698 | 956 | 1,470 |
| `heap_objects` last release | 437 | 629 | 885 | 1,397 |
| `branches` last branch | 4,232 | 12,494 | 23,502 | 45,524 |

1. **Alias reads in one expression.** After a store and a call, summing N
   reads through distinct aliases of the same box exhausts the 750,000-unit
   simple budget at 64. The expression itself grows. Separate its cost from
   alias resolution by varying the number of terms and aliases independently.
   With 64 aliases, reading just `q0->v` costs 1,447 units, repeating it 64
   times costs 152,123, and repeating `b->v` 64 times costs 3,955. Trace
   repeated work inside the assignment before attributing it to the call.
2. **Heap releases.** Each `drop_box` consumes one box. Its work is similar
   across positions within a function but grows with function size even at
   the last release. The existing position test at N = 12 misses this.
   Compare a fixed release across sizes, growing locals, retained objects
   and prior calls separately. The last N steps before the return are releases.
3. **Sequential branches.** At N = 128 the first branch costs 1,863 units
   and the last costs 45,524. The largest simple step stays at 494. Isolate
   split, join and proof construction with the arm size fixed before
   attributing the growth to a particular operation.

Other growth flags need interpretation. The deep chain reads N links and
the straight-line return ends N locals. The loop return grows by four
units per loop despite a single local. Trace the accumulated effects at
exit. In two repeat runs of `order_chain`, mean step time grew from
7–8 ms at N = 8 to 24–26 ms at N = 128 while maximum step work went
from 4,260 to 4,292. Profile for uncharged work under isolated load.

## What the existing checks establish

- The composition scan in `PureFactContext::recompute_content_fingerprint`
  runs on cleared or explicitly selected facts in the restriction paths
  reviewed. A separate ambient scan hashed typed pointer reads before the
  selected conditions were rebuilt. The typing index is now supplied after
  clearing. `restricting_one_condition_does_not_hash_unselected_pointer_reads`
  measures this at 4, 16, 64 and 256 unrelated reads.
- `prepared_call_obligations_execute_once_as_contract_and_context_grow`
  covers direct value calls with a precondition. Calls with argument
  definedness or live borrows can still need written preparation. Check
  invocation counts and replay on those paths separately.
- Statement and condition evidence check source and state continuity.
  Recording a statement no longer walks all ambient premises. Retained
  closing assumptions avoid reconstructing path facts where available.
  Check non-shared state comparisons, missing retained results and
  observation and rewrite producers separately. The
  [operation audit ledger](../docs/internals/verification-efficiency.md#operation-audit-ledger)
  tracks the limits of call framing, join and evidence coverage (C1, J1, E1).

## Acceptance

Add deterministic regressions at four or more sizes for the remaining
growth. Vary unrelated state independently of the selected inputs and
effects. Keep the existing budgets and thresholds. Run the full hunt above
and `cargo nextest run --lib -E 'test(/scaling_tests/)'`. Retire this item
when the measured growth is fixed or explained by the operation's own work
and the evidence paths satisfy the efficiency contract. Keep the contract
and regression tests.

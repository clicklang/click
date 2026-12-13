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

## Remaining measurements

Account for the operation's own effect when reading growth flags. The
deep chain reads N links and the straight-line return ends N locals.
In `order_chain`, compare exclusive step time under isolated load.
The timing flag can still trip from 8 to 256 links despite flat step work.

```sh
cargo build --profile profiling --bin click
python3 scripts/step-scaling-hunt.py --sizes 4,8,16,32,64,128
python3 scripts/step-scaling-hunt.py loops order_chain --steps --sizes 8,32,64,128
```

## Recent regressions covered

Deterministic work from the generated caller, measured with the debug
verifier. Use `--steps` to distinguish the releases from the final return.

| Operation | N = 8 | 32 | 64 | 128 |
| --- | ---: | ---: | ---: | ---: |
| `aliases` sum assignment | 10,791 | 41,535 | 82,527 | 164,511 |
| `heap_objects` first release | 440 | 444 | 446 | 448 |
| `heap_objects` last release | 373 | 373 | 373 | 373 |
| `branches` last branch | 1,989 | 1,995 | 1,995 | 2,001 |

The sum previously exceeded the 750,000-unit simple budget at 64.
Its regression covers a single path with exact signed 32-bit reads.
The release test grows private pointer slots. The branch test grows
previous interfaces while holding each new split and join fixed.
See [Verification Efficiency](../docs/internals/verification-efficiency.md)
for the scope of these checks.

In `loops`, each transition between a verified loop and a prepared step
used to restart the checked path context. The final return revisited four
facts per loop. The kernel now carries the checked facts across these
evaluation settings. `returns_after_loops_reuse_the_checked_path` measures
the final return and both arms of a branching return separately.

`order_chain` exposed repeated work in the implicit closer. The timing
log includes that work in the elapsed time of the enclosing `step()`
and charges it to the closer. The hunt now reports exclusive step time.
The first store still proves the upper bound along the chain. Later stores
extend the previous lower bound with one checked `int32_le_trans` application.
In the optimized 128-link hunt the final store's implicit work fell from
16,934 to 696 units. Every store from `x2` through `x128` took 696 units.
`ordered_index_lower_bounds_extend_the_previous_store` measures the final
store's implicit work at 4, 8, 16 and 32 links and checks proof replay.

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

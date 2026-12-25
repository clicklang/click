# Excluding a prefix by comparing keys

Run `click verify examples/ordered-keys` from the repository root. This
synthetic example checks the comparison step of a search. The caller
supplies sortedness up to the pivot. The proof establishes which keys can
be excluded after one comparison.

[order.click](order.click) defines `TotalOrder<K>` and proves the three
laws for `int32` with the usual integer comparison. Its `prefix` theorem
works for an arbitrary K with that bound. Given an earlier key `k`, pivot
`p` and target `t`, assume `not lt(p, k)` and `lt(p, t)`. Totality gives
`k == p` or `lt(k, p)`. Substitution or transitivity gives `lt(k, t)`.
Irreflexivity then excludes `k == t`. The equality case allows duplicate
keys even when two records have different payloads.

| Client | Evidence supplied by the program proof |
| --- | --- |
| [C](search.click) | `ByKey` relates the sign of the callback result to the order. The caller borrows both key fields and supplies a separate writable comparison counter. A negative result excludes the earlier key. |
| [C++](boolean.click) | `LessKey` gives both directions of a Boolean comparison. `caller` excludes each earlier key and `tied_keys` derives equality when both directions are false. |
| [Rust](compare.click) | The crate trait `Compare` models a counter and relates a signed result to the same key order. `Counted` inherits `before` and `Direct` overrides it. The `dyn` call retains its count and proves prefix exclusion without knowing the implementer. |
| [C++ templates](configured.click) | Clang checks the `KeyOrder` expression and selects an overload per specialization. The two `Search` bodies each verify against the selected relation. One uses the order on the inputs and the other reverses it. |

The order lives on projected keys. No comparison acquires permission to
read the records from an order law. Each call needs its own contract and
resources. Run the full directory check to include the imported law
proofs. Checking a client in isolation assumes its imported statements.

The Rust check reports `ordered_keys::Compare::cmp` as an external
assumption at the trait interface. This is the contract seen by a caller
with an abstract receiver. The two concrete implementations are checked
separately. In each concrete caller the binding step names the returned
object resource so that its initial count can discharge the precondition.

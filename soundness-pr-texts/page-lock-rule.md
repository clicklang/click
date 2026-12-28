# Contracts that remember a shared value from before the lock

**Decision:** land a rule that refuses such contracts, or keep the older fix that forgets the value at the lock.

## The hole

```c
int f(struct counter *c) {
    pthread_mutex_lock(&c->mu);
    int r = c->value;
    pthread_mutex_unlock(&c->mu);
    return r;
}
```
```
owns access: mutex_use(&c->mu, cs(c));
requires c->value == 5;
ensures result == 5;
```

Click accepts this today. It is false: another thread may change `c->value` before `f` gets the lock.

## The rule

A function that can lock a mutex, or receive a one-time publication, may only mention entry values of memory it owns or views at entry. Anything else is refused, and the message names the value and says to own it, view it, or state it in the protected resource.

## What it costs

| | Before | With the rule |
|---|---|---|
| False lock programs accepted | 37 of 59 | 0 |
| Correct everyday lock programs verified | 110 of 124 | 110 of 124 |
| Correct programs that only borrow the mutex, verified | 47 of 49 | 35 of 49 |
| Contracts about memory the function does hold, verified | 61 of 61 | 59 of 61 |
| Repository programs broken | - | 0 |

**The 12 lost programs** all state a protected value in `requires`, before locking. The result they prove is weaker than that and stays true. Dropping the line is enough for 11 of them. The twelfth, "flag", then needs a longer proof on master too. Moving the value into the resource verifies 11, and they then prove the stronger result.

| Program | Refused line | Way round, checked |
|---|---|---|
| Fixed value | `c->value == 5` | `fact c->value == 5` in the resource |
| Value from an argument | `c->value == n` | Resource takes `n`, with `fact c->value == n` |
| Not zero | `c->value != 0` | Same fact in the resource |
| Range | `0 <= c->value and c->value <= 10` | Same fact in the resource |
| Flag, then `if` | `c->value == 0` | Same fact in the resource |
| Empty ring | `c->len == 0` | Same fact in the resource |
| Second of two locks | `d->value == 9` | A resource for `d` with that fact |
| Whole array is zero | `forall k ... c->v[k] == 0` | Same fact in the resource, plus one `instantiate` in the proof |
| Same pointer | `c->data == p` | Resource takes `p`, with `fact c->data == p` |
| Value behind a pointer | `c->data == p`, `*p == n` | A small resource for the pointed-to cell, with `fact *p == n` |
| Published value | `ch->payload == 5` | Same fact in the published resource |
| Calls a locking function in a loop | `c->value == 5` | Drop the line; nothing used it |

The fact only works when it is true every time the mutex is unlocked. If it isn't, the original contract had no right to rely on it.

**The 2 lost contracts** use `k <= n - 1`, and `k < n - 1` with `q[k + 1]`. Click can't do that arithmetic in resource facts today either. `1 <= k and k < n implies q[k - 1] <= q[k]` works.

Also refused: a function that borrows the mutex, never locks it, and promises `c->value` is unchanged; and values at a point inside the body, such as `at(statement(0).entry, ...)`, in a contract that can lock.

## C++ and Rust

Click has no mutexes in C++ or Rust, so no C++ or Rust function can really lock yet. A contract can still name the right, so I checked that the rule applies there:

```
int32 increment(int32& value, int32& other) {       // C++
    owns mutex_use(&value);  owns value;  views other;
    requires value < 2147483647;  requires other == 5;
    ensures value == old(value) + 1;  ensures other == old(other);
}
fn bump(p: &mut Pair) -> i32 {                      // Rust
    owns mutex_use(p);  owns p.left;  views p.right;
    ensures p.left == 7;  ensures p.right == old(p.right);
}
```

Both verify. Each is refused if it states the other value without the `views` line.

## What it doesn't cover

- A contract that is declared but not verified is trusted, as today.
- A proof body can still state a stale value. No false result has come from that.


## UPDATE for f809e943d9 (merge into the page before sending; hold until gate + lane 21's attack)

Contracts about memory held: 61 of 61 on both. Replace "The 2 lost contracts" by:

**Array indexes.** Click follows one stated comparison, so `forall (k: int32) { 0 <= k and k < n - 1 implies q[k] <= q[k + 1] }` works with `q[0..n]` held. No further arithmetic. Refused until the bound is stated:

| Refused | Way round, checked |
|---|---|
| `0 <= i and i < n implies q[n - 1 - i] == 1` | Add `and defined(n - 1 - i)` before `implies` |
| `i == 1 or i == 2 implies q[i] == 1`, holding `q[0..4]` | Parenthesise the `or`, add `and 0 <= i and i < 4` |
| `0 <= i and i <= n - 1 and n <= 4 implies q[i] == 1`, holding `q[0..4]` | Add `and i < 4` |
| `q[n / 2] == 1` | Add `requires 0 <= n / 2 and n / 2 < n` |
| `m == q + 3`, then `m[-1]` | Write `q[2]` |

No checked way round: `q[n + k]` holding `q[0..n + i]`, a predicate as the guard, a condition nested in a second resource.

Not covered: row 425 (zero-count resources), its own fix.

Two more rows for the array-index table:
| `2 * i < n implies q[2 * i] == 1` | Name the index: `forall (k: int32) { 0 <= k and k < n and k == 2 * i implies q[k] == 1 }` |
| `u + h < 4u32`, then `q[u + h]` (unsigned) | Add `0u32 <= u + h` |

Checks on f809e943d9: gate, Clippy, 2,530 scaling tests ok; repository programs broken: 0. Audit pending. Lane 21 found no hole on 6741c27c97; rerun on f809e943d9 pending.
| `1u32 <= h`, then `q[u]`, holding `q[0u32..u + h]` | Add `requires 0u32 <= u + h and u + h <= 4294967295u32` |

HASH 29ee273e93: gate ok, repository programs broken 0, lane 21 clean (incl. ~110 wraps). Pending: strict Clippy, scaling, audit, lane 17's large sets, build together with row 425.
SPEED (optimised, 128 guarded reads): 0.5 ms per read p[k]; 2 ms for p[k+1] with k<n-1; 0.7 ms with bounds stated. Contracts without a lock pay nothing.

FINAL ADDITIONS (13:15): random contracts built to stress sums in range ends (`u + h`): only about 330 of 3,590 correct ones accepted; the others need the bound stated. Attacks with 425: 0 of 6,355 random (sums), 0 of 9,841 earlier random/handwritten (9 mislabelled), 0 of 11,055 older. Gate, Clippy, scaling, audit ok on the rule alone. Not run: nightly, gate of rule+425 together, newest master (merges without conflicts).

DECISION LINE (13:17, replaces the first): land the rule, or go back to an earlier fix that makes Click forget the value at the lock. Neither is on master.
| | Refuse the contract | Forget at the lock (7bc4d4a750) |
| Source lines without tests | about 1,700 added, 140 removed | about 575 added, 150 removed |
| Borrowed-mutex programs verified (47 of 49 before) | 35 of 49 | 46 of 49 (earlier build) |
| Everyday 110 programs | none lost | none lost |
| Works on master | merges cleanly | conflicts in four files; needs port incl. #8125's guard transfer and new attacks |
| Where a mistake could hide | one check on contracts | every lock, atomic load, call, loop (one gap found there, repaired) |

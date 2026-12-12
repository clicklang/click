# An algebraic witness closes across a disjoint store

The body rebuilds the invariant after writing `visited`. The loop closer must
check that same array-dependent proposition at the back edge.

```c filename=algebraic_existential_backedge_state.c
void traverse(int32 *next, int32 *visited) {
    int32 cur = 0;
    while (visited[cur] == 0) {
        visited[cur] = 1;
        cur = next[cur];
    }
}
```

```click
verifying "algebraic_existential_backedge_state.c";

function walk(next: int32[], from: int32, fuel: Nat) -> int32 decreases fuel {
    match fuel {
        Nat::Zero => from,
        Nat::Succ(previous) => next[walk(next, from, previous)],
    }
}

void traverse(int32 *next, int32 *visited) diverges {
    views next[0..1];
    owns visited[0..1];
    requires separate(memory(next[0..1]), memory(visited[0..1]));
    requires next[0] == 0;
} by {
    step();
    step();
    loop diverges {
        invariant cur == 0;
        invariant next[0] == 0;
        invariant exists (fuel: Nat) { walk(next, 0, fuel) == cur };
        views next[0..1];
        owns visited[0..1];
        initialize by {
            have cur == 0;
            have next[0] == 0;
            have exists (fuel: Nat) { walk(next, 0, fuel) == cur } by {
                witness(Nat::Zero);
                reveal(walk(next, 0, Nat::Zero));
            }
            close();
        }
        maintain by {
            have separate(memory(visited[cur]), memory(next[0])) by {
                rewrite(cur, 0);
                close();
            }
            step();
            have next[0] == at(statement(1).statement(0).entry, next[0]) by {
                have separate(loop(0).statement(0).footprint, memory(next[0])) by {
                    deduce(
                        at(statement(1).statement(0).entry, separate(memory(visited[cur]), memory(next[0])))
                    );
                }
                preserve(memory(next[0]), loop(0).statement(0));
            }
            have next[0] == 0;
            step();
            have exists (fuel: Nat) { walk(next, 0, fuel) == cur } by {
                witness(Nat::Succ(Nat::Zero));
                reveal(walk(next, 0, Nat::Zero));
                reveal(walk(next, 0, Nat::Succ(Nat::Zero))); rewrite(walk(next, 0, Nat::Succ(Nat::Zero())), (next[walk(next, 0, Nat::Zero())] as int32));
                close();
            }
        }
    }
}
```

```expect
pass
```

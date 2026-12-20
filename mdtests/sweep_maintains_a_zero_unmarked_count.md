# a counting invariant survives the store that changes the count

`sweep` marks every cell of `visited[0..n]`. Its termination is the ordinary
`decreases n - i`; the counting content is the invariant
`unmarked(visited, 0, i) == 0`, that everything below the cursor is marked.

Two steps of the body need memory reasoning the proof does not spell out.
Appending the written cell reads it out of the state the store produced, so
the append law's last cell is the value that store wrote. Carrying the
invariant past the cursor's own `i++` needs the array argument `unmarked`
folds over to name the same state on both sides of a step that writes only
a local, which is what a block epoch gives it.

The prefix is preserved by ordinary proof steps. For each `k < i`,
`separate_elements` separates `visited[k]` from the endpoint store, and
`close()` establishes its equality with the iteration-entry read. The existing
`unmarked_frame` lemma turns these cell equalities into equality of the prefix
counts. Rewriting then reuses the entry invariant. The enlarged prefix after
`i++` follows from `click::fold::int32_append`. The companion
`sweep_prefix_survives_its_endpoint_store.md` also checks expansion
with the imported lemma.

```c filename=sweep_maintains_a_zero_unmarked_count.c
void sweep(int32 visited[], int32 n) {
    for (int32 i = 0; i < n; i++) {
        visited[i] = 1;
    }
}
```

```click
verifying "sweep_maintains_a_zero_unmarked_count.c";

import "unmarked_count_lemmas.click";

void sweep(int32 visited[], int32 n) {
    requires 0 <= n;
    requires n <= 1073741823;
    owns visited[0..n];
} by {
    step();
    step();
    have 0 <= 0;
    have unmarked(visited, 0, 0) == 0 by {
        reveal(unmarked(visited, 0, 0));
        close();
    }
    loop {
        decreases n - i;
        invariant 0 <= i;
        invariant i <= n;
        invariant unmarked(visited, 0, i) == 0;
        owns visited[0..n];
        initialize by { close(); }
        maintain by {
            let iter = statement(0).statement(0).entry;
            have i < 2147483647 by {
                deduce(i < n, n <= 1073741823);
            }
            have viewable(visited[0..n]) by { observe(visited[0..n]); close(); }
            step();
            have unmarked(visited, 0, i) == 0 by {
                have forall (k: int32) {
                    0 <= k and k < i implies visited[k] == at(iter, visited[k])
                } by {
                    intro() {
                        intro() {
                            have k < n by { deduce(k < i, i < n); }
                            have i != k by { deduce(k < i); }
                            have separate(memory(visited[i]), memory(visited[k])) by {
                                apply(click::separation::separate_elements(visited, i, k));
                            }
                            have separate(loop(0).statement(0).footprint, memory(visited[k])) by {
                                deduce(separate(memory(visited[i]), memory(visited[k])));
                            }
                            close();
                        }
                    }
                }
                have viewable(visited[0..n]) by { observe(visited[0..n]); close(); }
                have 0 <= 0 by { close(); }
                have i <= i by { close(); }
                apply(unmarked_frame(visited, at(iter, visited), 0, n, i, i));
                rewrite(unmarked(visited, 0, i), unmarked(at(iter, visited), 0, i));
                close();
            }
            have unmarked(visited, 0, i + 1) == 0 by {
                reveal(unmarked(visited, 0, i));
                reveal(unmarked(visited, 0, i + 1));
                apply(click::fold::int32_append(0, i, 0, |acc: Integer, k: int32| -> Integer { acc + to_integer(if visited[k] == 0 { 1 } else { 0 }) }));
                close();
            }
            step();
        }
    }
}
```

```expect
pass
```

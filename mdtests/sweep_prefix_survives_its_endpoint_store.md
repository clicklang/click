# The sweep's prefix count survives the endpoint store

`unmarked(visited, 0, i)` reads only `visited[0..i]`, and the store writes
`visited[i]`, at the prefix's end. Pointwise preservation and the imported
`unmarked_frame` lemma carry the count across the store. The C mdtest
expansion test checks that the resulting proof replays with that import.

```c filename=sweep_prefix_survives_its_endpoint_store.c
void sweep(int32 visited[], int32 n) {
    for (int32 i = 0; i < n; i++) {
        visited[i] = 1;
    }
}
```

```click
verifying "sweep_prefix_survives_its_endpoint_store.c";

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
            observe(visited[0..n]);
            have i < 1073741823 by {
                deduce(i < n, n <= 1073741823);
            }
            have i < 2147483647 by { deduce(i < 1073741823); }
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

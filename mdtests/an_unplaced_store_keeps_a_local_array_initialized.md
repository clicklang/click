# an unplaced store keeps a local array initialized

`loc[u] = 7` under `0 <= u < 2` may write either element of a fully written
automatic array, so the store forgets both cached values. It used to forget
that they were ever written too: automatic storage had no initialization
record apart from its cells, so the read of `loc[0]` after the store was
refused as a read of uninitialized storage. A store only ever initializes
bytes; the memory's initialization record now keeps the forgotten cells'
bytes, and the read is an ordinary load of an initialized element whose value
is the one the facts leave open: `7` if `u == 0`, the old `5` otherwise.

So `result >= 5` and the disjunction both verify, and `result == 5` (below,
in `mdtests/an_unplaced_store_leaves_a_local_element_value_open.md`) is an
ordinary unclosed goal rather than undefined behavior.

```c filename=an_unplaced_store_keeps_a_local_array_initialized.c
int32 may_hit_either(int32 u) {
    int32 loc[2];
    loc[0] = 5;
    loc[1] = 5;
    loc[u] = 7;
    return loc[0];
}

int32 old_or_new(int32 u) {
    int32 loc[2];
    loc[0] = 5;
    loc[1] = 5;
    loc[u] = 7;
    return loc[0];
}

int32 any_element(int32 u, int32 v) {
    int32 loc[2];
    loc[0] = 5;
    loc[1] = 6;
    loc[u] = 7;
    return loc[v];
}
```

```click
import click::separation;
verifying "an_unplaced_store_keeps_a_local_array_initialized.c";

int32 may_hit_either(int32 u) {
    requires 0 <= u;
    requires u < 2;
    ensures result >= 5;
} by {
    step(); step(); step();
    mark before_store;
    step();
    have loc[0] == 5 or loc[0] == 7 by {
        if u == 0 {
            have &loc[0] == &loc[u] by { rewrite(u, 0); close(); }
            have loc[0] == 7 by { rewrite(&loc[0], &loc[u]); close(); }
            close();
        } else {
            have separate(memory(loc[u]), memory(loc[0])) by {
                apply(separation::separate_elements(loc, u, 0));
            }
            have separate(statement(3).footprint, memory(loc[0])) by {
                deduce(separate(memory(loc[u]), memory(loc[0])));
            }
            have loc[0] == at(before_store, loc[0]) by {
                preserve(memory(loc[0]), statement(3));
            }
            have loc[0] == 5 by { rewrite(loc[0], at(before_store, loc[0])); close(); }
            close();
        }
    }
}

int32 old_or_new(int32 u) {
    requires 0 <= u;
    requires u < 2;
    ensures result == 5 or result == 7;
} by {
    step(); step(); step();
    mark before_store;
    step();
    have loc[0] == 5 or loc[0] == 7 by {
        if u == 0 {
            have &loc[0] == &loc[u] by { rewrite(u, 0); close(); }
            have loc[0] == 7 by { rewrite(&loc[0], &loc[u]); close(); }
            close();
        } else {
            have separate(memory(loc[u]), memory(loc[0])) by {
                apply(separation::separate_elements(loc, u, 0));
            }
            have separate(statement(3).footprint, memory(loc[0])) by {
                deduce(separate(memory(loc[u]), memory(loc[0])));
            }
            have loc[0] == at(before_store, loc[0]) by {
                preserve(memory(loc[0]), statement(3));
            }
            have loc[0] == 5 by { rewrite(loc[0], at(before_store, loc[0])); close(); }
            close();
        }
    }
}

int32 any_element(int32 u, int32 v) {
    requires 0 <= u;
    requires u < 2;
    requires 0 <= v;
    requires v < 2;
    ensures result == result;
}
```

```expect
pass
```

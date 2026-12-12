# A claim true in only one alias case of a load is refused

The negative of
[`a_load_that_may_read_an_earlier_store_splits_into_its_cases.md`](a_load_that_may_read_an_earlier_store_splits_into_its_cases.md).
`r = g[0]` reads the `7` that `g[u] = 7` stored only when `u == 0`; for any
other `u` it reads the entry value. The implicit tail splits the load into
those two cases and continues each, and the claim `result == 8` holds only in the first.
The refusal is the ordinary unclosed goal of the other case, where the result
is the entry value of `g[0]` plus one. Its proof context names that case,
`0 != u`, on a line of its own, with the equality that carries `g[0]` across
the store. The proof states that equality explicitly: a `preserve` across
`g[u] = 7`, from `separate_elements` and `u != 0`.

```c filename=a_claim_true_in_one_alias_case_is_refused.c
int32 g[4];

int32 planned(int32 u) {
    int32 r;
    g[u] = 7;
    r = g[0];
    r = r + 1;
    return r;
}
```

```click
verifying "a_claim_true_in_one_alias_case_is_refused.c";

int32 planned(int32 u) {
    requires 0 <= u;
    requires u < 4;
    requires g[0] < 100;
    owns g[0..4];
    ensures result == 8;
} by {
    step();
    step();
    let before_store = region(2).entry;
    step();
    have u != 0 implies g[0] == at(before_store, g[0]) by {
        if u == 0 {
            close();
        } else {
            have separate(memory(g[u]), memory(g[0])) by {
                apply(click::separation::separate_elements(g, u, 0));
            }
            have separate(statement(1).footprint, memory(g[0])) by {
                deduce(separate(memory(g[u]), memory(g[0])));
            }
            have g[0] == at(before_store, g[0]) by {
                preserve(memory(g[0]), statement(1));
            }
            close();
        }
    }
}
```

```expect
fail: `ensures result == 8` failed for `8:5 (in planned)` path 1: unclosed goal: result == 8; left side evaluated to at(statement(1).exit, g[0]) + 1, right side evaluated to 8
proof context for the goal:
  case: [0 != u, at(statement(1).exit, g[0]) == old(g[0])]
```

# a call whose write set starts at the fold's end is framed

`fill` owns `v[lo..n]`, so the call's checked write set is `v[i..n]`. With
`i <= n` that range is well formed and starts exactly where `zeros(v, 0, i)`
ends, so the application survives the call. The proof applies
`separate_adjacent_ranges`, restricts separation to the
call's recorded footprint and each selected cell, then uses `close()` to equate each entry
read with its current value. An induction lemma lifts those equalities to the fold.

```c filename=fold_read_transport_across_a_call_with_a_checked_write_set.c
void fill(int32 *v, int32 lo, int32 n) {
    v[lo] = 1;
}

void caller(int32 *v, int32 i, int32 n) {
    fill(v, i, n);
}
```

```click
import "fold_read_transport_lemmas.click";
verifying "fold_read_transport_across_a_call_with_a_checked_write_set.c";

void fill(int32 *v, int32 lo, int32 n) {
    requires 0 <= lo;
    requires lo < n;
    owns v[lo..n];
}

void caller(int32 *v, int32 i, int32 n) {
    requires 0 <= i;
    requires i < n;
    owns v[0..n];
    ensures zeros(v, 0, i) == old(zeros(v, 0, i));
} by {
    have zeros(at(statement(0).entry, v), 0, i) == zeros(at(statement(0).entry, v), 0, i) by close();
    have i <= n by { deduce(i < n); }
    have 0 <= 0 by { close(); }
    have viewable(v[0..n]) by { observe(v[0..n]); close(); }
    have contains(memory(v[0..n]), memory(v[0..i])) by {
        apply(click::separation::contains_subrange(v, 0, n, 0, i));
    }
    have viewable(v[0..i]) by {
        apply(click::separation::viewable_restrict(memory(v[0..n]), memory(v[0..i])));
    }
    have 0 <= to_integer(n - i) by { close(); }
    have to_integer(n - i) <= 1073741823 by { close(); }
    step();
    have zeros(v, 0, i) == zeros(at(statement(0).entry, v), 0, i) by {
        have forall (k: int32) { 0 <= k and k < i implies at(statement(0).entry, v[k]) == v[k] } by {
            intro() {
                intro() {
                    have separate(memory(v[0..i]), memory(v[i..n])) by {
                        apply(click::separation::separate_adjacent_ranges(v, 0, i, n));
                    }
                    have separate(memory(v[i..n]), memory(v[0..i])) by {
                        apply(click::separation::separate_symm(memory(v[0..i]), memory(v[i..n])));
                    }
                    have contains(memory(v[0..i]), memory(v[k])) by {
                        apply(click::separation::contains_element(v, 0, i, k));
                    }
                    have contains(memory(v[i..n]), memory(v[i..n])) by {
                        apply(click::separation::contains_refl(memory(v[i..n])));
                    }
                    have separate(memory(v[i..n]), memory(v[k])) by {
                        apply(click::separation::separate_restrict(memory(v[i..n]), memory(v[0..i]), memory(v[i..n]), memory(v[k])));
                    }
                    have contains(memory(v[k]), memory(v[k])) by {
                        apply(click::separation::contains_refl(memory(v[k])));
                    }
                    have separate(statement(0).footprint, memory(v[k])) by {
                        apply(click::separation::separate_restrict(memory(v[i..n]), memory(v[k]), statement(0).footprint, memory(v[k])));
                    }
                    close();
                }
            }
        }
        have viewable(v[0..n]) by { observe(v[0..n]); close(); }
        have viewable(v[0..i]) by {
            apply(click::separation::viewable_restrict(memory(v[0..n]), memory(v[0..i])));
        }
        have i <= 1073741823 by { close(); }
        apply(same_zeros(at(statement(0).entry, v), v, 0, i, i));
        close();
    }
}
```

```expect
pass
```

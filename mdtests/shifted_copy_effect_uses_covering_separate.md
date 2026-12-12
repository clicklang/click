# shifted copy effect uses covering separate facts

This checks that a shifted loop write footprint can use a broader separation
requirement. The loop only mutates `dst[1..n]`, stated as
`(dst + 1)[0..n - 1]`, while the requirement states that the whole
`dst[0..n]` range is separate from `src[0..n]`.

```c filename=shifted_copy_effect_uses_covering_separate.c
int32 shifted_copy_effect_uses_covering_separate(int32 dst[], int32 src[], int32 n) {
    int32 i;
    i = 1;
    while (i < n) {
        dst[i] = src[i];
        i = i + 1;
    }
    return i;
}
```

```click
verifying "shifted_copy_effect_uses_covering_separate.c";

int32 shifted_copy_effect_uses_covering_separate(int32 dst[], int32 src[], int32 n) {
    requires n >= 1;
    requires n <= 2147483647;
    consumes dst[0..n];
    views src[0..n];
    requires separate(memory(dst[0..n]), memory(src[0..n]));
    ensures source_unchanged: forall (k: int32) {
        0 <= k and k < n implies src[k] == old(src[k])
    };
    ensures returns_n: result == n;
} by {
    step();
    step();
    have separate(memory((dst + 1)[0..n - 1]), memory(src[0..n])) by { close(); }
    loop {
        decreases n - i;
        invariant i >= 1;
        invariant i <= n;
        owns (dst + 1)[0..n - 1];
        invariant forall (k: int32) { 0 <= k and k < n implies src[k] == old(src[k]) };
        maintain by {
            let iteration = statement(2).statement(0).entry;
            step();
            step();
            have forall (k: int32) { 0 <= k and k < n implies src[k] == old(src[k]) } by {
                intro() {
                    intro() {
                        have 0 <= k;
                        have k < n;
                        have at(iteration, src[k]) == old(src[k]) by {
                            instantiate(forall (j: int32) {
                                at(iteration, 0) <= at(iteration, j) and at(iteration, j) < at(iteration, n)
                                implies at(iteration, src[j]) == old(src[j])
                            }, k);
                            close();
                        }
                        have contains(memory(dst[0..n]), memory(dst[at(iteration, i)])) by {
                            apply(click::separation::contains_element(dst, 0, n, at(iteration, i)));
                        }
                        have contains(memory(src[0..n]), memory(src[k])) by {
                            apply(click::separation::contains_element(src, 0, n, k));
                        }
                        have separate(memory(dst[at(iteration, i)]), memory(src[k])) by {
                            apply(click::separation::separate_restrict(memory(dst[0..n]), memory(src[0..n]),
                                memory(dst[at(iteration, i)]), memory(src[k])));
                        }
                        have separate(loop(0).statement(0).footprint, memory(src[k])) by {
                            deduce(separate(memory(dst[at(iteration, i)]), memory(src[k])));
                        }
                        have at(loop(0).statement(0).exit, src[k]) == at(iteration, src[k]) by {
                            preserve(memory(src[k]), loop(0).statement(0));
                        }
                        have separate(loop(0).statement(1).footprint, memory(src[k])) by { deduce(); }
                        have src[k] == at(loop(0).statement(1).entry, src[k]) by {
                            preserve(memory(src[k]), loop(0).statement(1));
                        }
                        close();
                    }
                }
            }
        }
    }
    step();
    close();
}
```

```expect
pass
```

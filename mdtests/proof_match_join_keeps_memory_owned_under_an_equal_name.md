# a proof `match` keeps memory it owns under an equal name

The function owns `*q` and knows `p == q`, so it may write `*p`. The proof
splits on a model first and rejoins through an interface that names an
unrelated resource. The joined proof still owns `*q`, and still knows the
equality, so the write through `p` is still allowed.

```c filename=proof_match_join_keeps_memory_owned_under_an_equal_name.c
void f(int *p, int *q) {
    *p = 1;
}
```

```click
verifying "proof_match_join_keeps_memory_owned_under_an_equal_name.c";

spec enum Tr { E, N, }

resource tr() { field m: Tr; }

void f(int32* p, int32* q) {
    owns *q;
    owns u: tr();
    requires p == q;
    ensures *p == 1;
} by {
    match u.m ensuring { owns u: tr(); } {
        Tr::E => { },
        Tr::N => { },
    }
    step();
    step();
    close();
}
```

```expect
pass
```

# A returned split can refute one arm by opening a resource

The fact excluding `Tag::A` is inside `n`. The impossible arm can use it
without consuming the instance on the surviving path.

```c filename=return_refutation.c
int by_if(int x) { return x; }
int by_cases(int x) { return x; }
```

```click
verifying "return_refutation.c";

spec enum Tag { A, B }
resource tag() { field model: Tag; }
resource non_a() {
    field model: Tag;
    fact model != Tag::A;
}

int32 by_if(int32 x) {
    owns r: tag();
    owns n: non_a();
    requires r.model == n.model;
    ensures result == x;
    ensures n.model == old(n.model);
} by {
    step();
    if r.model == Tag::A {
        unfold(n);
        have false by close();
        close();
    } else {}
    have r.model != Tag::A;
    close();
}

int32 by_cases(int32 x) {
    owns r: tag();
    owns n: non_a();
    requires r.model == n.model;
    ensures result == x;
    ensures n.model == old(n.model);
} by {
    step();
    cases ensuring { fact result == x; } {
        r.model != Tag::A => {}
        r.model == Tag::A => {
            unfold(n);
            have false by close();
            close();
        }
    }
    have r.model != Tag::A;
    close();
}
```

```expect
pass
```

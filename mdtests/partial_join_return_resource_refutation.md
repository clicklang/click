# A returned split can refute one arm by opening a resource

The fact excluding `Tag::A` is inside `n`. The impossible arm can use it
without consuming the instance on the surviving path. An empty split
before or after opening the resource leaves that proof unchanged. When
both inner arms refute their case, the outer join has just one survivor.

```c filename=return_refutation.c
int by_if(int x) { return x; }
int by_cases(int x) { return x; }
int by_match(int x) { return x; }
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
        if x == 1 {} else {}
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
            if x == 1 {} else {}
            have false by close();
            close();
        }
    }
    have r.model != Tag::A;
    close();
}

int32 by_match(int32 x) {
    owns r: tag();
    owns n: non_a();
    requires r.model == n.model;
    ensures result == x;
    ensures n.model == old(n.model);
} by {
    step();
    match r.model {
        Tag::A => {
            if x == 1 {
                unfold(n);
                have false by close();
                close();
            } else {
                unfold(n);
                have false by close();
                close();
            }
        },
        Tag::B => {}
    }
    have r.model != Tag::A;
    close();
}
```

```expect
pass
```

# A call map supplies a list to a contract

The body must work for every list satisfying the precondition. Its caller
supplies the list in the proof, without adding a C argument.

```c filename=first.c
int first(int x) { return x; }
int run(void) { return first(7); }
```

```click
verifying "first.c";

function head(xs: List<int32>) -> int32 {
    match xs {
        List::Nil => 0,
        List::Cons(h, t) => h,
    }
}

int first(int x) {
    let xs: List<int32>;
    requires x == head(xs);
    ensures result == head(xs);
}

int run() {
    ensures result == 7;
} by {
    step(first, { xs: List<int32>::Cons(7, List<int32>::Nil) });
}
```

```expect
pass
```

# A qualified pointer under a `let` of its name reads its own state

The first array of `k` is the entry one, which holds 1. The `let` gives its name
to the second array, and `program::p` still reads the first one where it is.

```c filename=program_pointer_under_a_let_reads_its_own_state.c
void f(int *p) { p[0] = 5; }
```

```click
verifying "program_pointer_under_a_let_reads_its_own_state.c";

predicate k(p: int32*, q: int32*) { (let p = q; program::p[0]) == 1 }

void f(int32* p) {
    owns p[0..1];
    requires p[0] == 1;
    ensures p[0] == 5;
} by {
    step();
    have k(old(p), p) by {
        reveal(k(old(p), p));
        close();
    }
    step();
    close();
}
```

```expect
pass
```

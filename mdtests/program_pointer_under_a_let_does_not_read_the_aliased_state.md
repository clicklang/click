# A qualified pointer under a `let` of its name does not read the alias's state

`old(p)` and `p` are one address in two states. `program::p[0]` is the entry
value 1. Reading it where the `let` name reads would give 5.

```c filename=program_pointer_under_a_let_does_not_read_the_aliased_state.c
void f(int *p) { p[0] = 5; }
```

```click
verifying "program_pointer_under_a_let_does_not_read_the_aliased_state.c";

predicate k(p: int32*, q: int32*) { (let p = q; program::p[0]) == 5 }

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
fail: could not establish `k(old(p), p)`
```

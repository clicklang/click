# Finishing proof arms run their own implicit tails

The `then` arm takes no step and the `else` arm takes one. They end at
different program points. Each arm uses `finish()` to run its own implicit
tail and prove the function's postcondition on its own path.

```c filename=a_proof_if_that_ends_the_proof_names_the_implicit_tail.c
void dec(int32* p) {
    if (*p == 1) {
        *p = 0;
    } else {
        *p = *p - 1;
    }
}
```

```click
verifying "a_proof_if_that_ends_the_proof_names_the_implicit_tail.c";

void dec(int32* p) {
    owns p[0..1];
    requires 1 <= p[0];
    ensures p[0] == old(p[0]) - 1;
} by {
    if p[0] == 1 {
        finish();
    } else {
        step();
        finish();
    }
}
```

```expect
pass
```

# A struct assignment in a loop does not keep its target's padding

The copy may carry `q`'s padding byte into `a`, in a loop as outside one
(C11 6.2.6.1p6). GCC gives `a` the byte of `q`.

```c filename=copy.c
struct s { int *p; int k; };
void f(struct s *a, struct s *q) {
    int i = 0;
    while (i < 3) {
        *a = *q;
        i = i + 1;
    }
}
```

```click
verifying "copy.c";

void f(struct s *a, struct s *q) {
    owns *a;
    views *q;
    ensures (a as (uint8 *))[12] == old((a as (uint8 *))[12]);
} by {
    step_until(loop(0).entry);
    loop {
        invariant i <= 3;
        invariant (a as (uint8 *))[12] == old((a as (uint8 *))[12]);
        decreases 3 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: closure body did not prove every invariant obligation
```

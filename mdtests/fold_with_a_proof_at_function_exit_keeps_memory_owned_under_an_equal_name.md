# a `fold` with a written proof at function exit keeps memory owned under an equal name

After the return, the outcome holds the resources. The first fold needs a
written proof and changes them; the second fold still finds `*q` under its
equal name `p`.

```c filename=fold_with_a_proof_at_function_exit_keeps_memory_owned_under_an_equal_name.c
void f(int *p, int *q, int *o, int n) {
    *o = 1;
}
```

```click
verifying "fold_with_a_proof_at_function_exit_keeps_memory_owned_under_an_equal_name.c";

resource cell(o: int32*) { owns *o; }
resource five(o: int32*, n: int32) { owns *o; fact n == 5; }

void f(int32* p, int32* q, int32* o, int32 n) {
    consumes *q;
    consumes *o;
    requires p == q;
    requires n == 5;
    produces five(o, n);
    produces cell(p);
} by {
    step_until(function.exit);
    fold(five(o, n)) by { rewrite(n, 5); close(); }
    fold(cell(p));
}
```

```expect
pass
```

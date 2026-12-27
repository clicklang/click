# a `fold` with a written proof keeps memory owned under an equal name

The body fact of `five(o, n)` needs a written proof, which runs on its own
branch before the fold is committed. The function still owns `*q` afterwards,
and `p == q` still makes `*p` that memory.

```c filename=fold_with_a_proof_keeps_memory_owned_under_an_equal_name.c
void f(int *p, int *q, int *o, int n) {
    *p = 1;
}
```

```click
verifying "fold_with_a_proof_keeps_memory_owned_under_an_equal_name.c";

resource five(o: int32*, n: int32) { owns *o; fact n == 5; }

void f(int32* p, int32* q, int32* o, int32 n) {
    owns *q;
    owns five(o, n);
    requires p == q;
    ensures *p == 1;
} by {
    unfold(five(o, n));
    fold(five(o, n)) by { rewrite(n, 5); close(); }
    step();
    step();
    close();
}
```

```expect
pass
```

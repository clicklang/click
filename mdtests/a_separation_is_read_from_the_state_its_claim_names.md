# A separation is read from the state its claim names

At the exit `l` has been given away. At each point the claims name, the function
owned `l` and `*q` both, so they were separate there, although nothing was
proved at that point.

```c filename=a_separation_is_read_from_the_state_its_claim_names.c
struct h { int cap; int len; };
void touch(int *q) { *q = 5; }
void keep(struct h *n, int *d) { }
void eat(struct h *n, int *d) { }
void f(struct h *n, int *d, int *q) { touch(q); keep(n, d); *q = 2; eat(n, d); }
```

```click
verifying "a_separation_is_read_from_the_state_its_claim_names.c";
resource vec(p: struct h*, d: int32*) { field tag: int32; owns *p; owns d[0..p->len]; }
void touch(int32* q) { owns *q; } by { step_until(function.exit); close(); }
void keep(struct h* n, int32* d) { owns l: vec(n, d); } by { step_until(function.exit); close(); }
void eat(struct h* n, int32* d) { consumes l: vec(n, d); } by { step_until(function.exit); close(); }
void f(struct h* n, int32* d, int32* q) { consumes l: vec(n, d); owns *q; } by {
    with (l) { step(); }
    have separate(at(function.entry, l), memory(*q)) by { close(); }
    unfold(l);
    let l = fold(vec(n, d), { tag: 0 });
    step_until(function.exit);
    have separate(at(call(keep, 0).entry, l), memory(*q)) by { close(); }
    have separate(at(call(eat, 0).entry, l), memory(*q)) by { close(); }
    close();
}
```

```expect
pass
```

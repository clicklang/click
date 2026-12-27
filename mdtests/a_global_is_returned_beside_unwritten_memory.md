# A global is returned beside unwritten memory

`f` owns the global apart from `r`, so the unwritten bytes of `r` are no part
of it. `skip` writes neither.

```c filename=a_global_is_returned_beside_unwritten_memory.c
int gg;
int table[3];

void f(int *r) {
    *r = 1;
}

void skip(int *r) {
}
```

```click
verifying "a_global_is_returned_beside_unwritten_memory.c";

void f(int32* r) {
    consumes uninitialized(r[0..1]);
    produces *r;
    owns gg;
    owns table[0..3];
}

void skip(int32* r) {
    owns uninitialized(r[0..1]);
    owns gg;
}
```

```expect
pass
```

# A vector with a `size_t` length does not read its spare part

Elements from `len` to `cap` may be unwritten.

```c filename=t.c
struct vec { int *data; unsigned long len; unsigned long cap; };
int f(struct vec *o, unsigned long i) { int r = o->data[i]; return r; }
```

```click
verifying "t.c";

resource v(o: struct vec*) {
    owns *o;
    owns o->data[0..o->len];
    owns uninitialized(o->data[o->len..o->cap]);
    fact o->len <= o->cap;
    fact o->cap <= 1000;
    fact separate(memory(*o), memory(o->data[0..o->cap]));
}

int32 f(struct vec* o, uint64 i) {
    owns v(o);
    requires i < o->cap;
    ensures result == result;
} by {
    unfold(v(o));
    step_until(function.exit);
    fold(v(o));
    close();
}
```

```expect
fail: read of uninitialized storage
```

# A vector with a `size_t` length does not grow without a store

The new last element was never written.

```c filename=t.c
struct vec { int *data; unsigned long len; unsigned long cap; };
void f(struct vec *o, int x) { o->len = o->len + 1; }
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

void f(struct vec* o, int32 x) {
    owns v(o);
    requires o->len < o->cap;
} by {
    unfold(v(o));
    step_until(function.exit);
    fold(v(o));
    close();
}
```

```expect
fail: as initialized memory, but
```

# An int written through one call pointer is read through another

`c` is `w` and `d` is `w + 1`, each known only from what a call ensures, so
`d[1]` is the element `c[2]` wrote.

```c filename=an_int_written_through_one_call_pointer_is_read_through_another.c
int *same(int *p);
int f(int *w, int x) {
    int *c = same(w);
    int *d = same(w + 1);
    c[2] = x;
    return d[1];
}
```

```click
verifying "an_int_written_through_one_call_pointer_is_read_through_another.c";
extern int32* same(int32* p) { ensures result == p; }
int32 f(int32* w, int32 x) { consumes uninitialized(w[0..4]); ensures result == x; }
```

```expect
pass
```

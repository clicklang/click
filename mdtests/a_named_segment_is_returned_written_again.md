# A named memory segment is returned once it is written again

`hide` may leave `*p` unwritten, and the store writes it again.

```c filename=named.c
void hide(int *p);
void clear(int *p) { hide(p); *p = 0; }
```

```click
verifying "named.c";

extern void hide(int32* p) {
    consumes *p;
    produces uninitialized(*p);
}

void clear(int32* p) {
    owns cell: *p;
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```

# A store changes a function that reads through a derived pointer

`let q = p + 0` binds an address, so opening `old(val(p))` through it must not
read current memory.

```c filename=reveal.c
void overwrite(int *p) {
    p[0] = 2;
}
```

```click
verifying "reveal.c";

function val(p: int32*) -> int32 { let q = p + 0; q[0] }

void overwrite(int32* p) {
    owns p[0..1];
    ensures old(val(p)) == val(p);
}
```

```expect
fail:old(val(p)) == val(p)
```

# A postfix store may not write its own cursor

`p` points to its own first byte, so the store and the increment change one
object with no sequence point between them (C11 6.5p2).

```c filename=self.c
int f(void) {
    unsigned char *p = 0;
    void *self = &p;
    p = self;
    *p++ = 1;
    return 0;
}
```

```click
verifying "self.c";
int32 f() { ensures result == 0; }
```

```expect
fail: must be separate from `p`, updated without a sequence point between them
```

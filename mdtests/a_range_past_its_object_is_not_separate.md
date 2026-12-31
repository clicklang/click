# A range past its object is not separate from the next one

`y` can start where `x` ends, so the bytes after `x` are not separate from `y`.

```c filename=t.c
int x;
int y;
int f(void) { return 0; }
```

```click
verifying "t.c";
int32 f() { ensures result == 0; } by {
    have separate(memory((&x)[1..2]), memory((&y)[0..1])) by { close(); }
    step();
    close();
}
```

```expect
fail: could not establish `separate(memory((&x)[1..2]), memory((&y)[0..1]))`
```

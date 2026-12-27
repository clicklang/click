# A variable range is returned beside unwritten bytes

`p` is owned in two pieces of which one has a variable length. Nothing relates it to `u`.

```c filename=t.c
void f(unsigned char *p, unsigned char *u, unsigned long n) {
    p[0] = 1;
}
```

```click
verifying "t.c";
void f(uint8* p, uint8* u, uint64 n) {
    requires 1 <= n and n < 100;
    owns p[0..1];
    owns p[1..n];
    owns uninitialized(u[0..4]);
}
```

```expect
pass
```

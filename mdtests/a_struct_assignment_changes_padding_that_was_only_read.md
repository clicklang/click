# A struct assignment changes padding that was only read

The target's padding byte is read but never written before the assignment, so
nothing but the caller's memory gives its value. It may still change
(C11 6.2.6.1p6).

```c filename=copy.c
struct s { char a; int b; };
int f(struct s *d, struct s *e) {
    unsigned char *p = (unsigned char *)(void *)d;
    unsigned char old = p[1];
    *d = *e;
    return p[1] == old;
}
```

```click
verifying "copy.c";
int32 f(struct s* d, struct s* e) {
    owns d[0..1];
    views e[0..1];
    ensures result == 1;
}
```

```expect
fail: `ensures result == 1` failed
```

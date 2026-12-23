# A selected struct copied through null is refused

`p` is null when the copy writes through it. The copy ends in undefined
behavior; it is not a statement with no successors.

```c filename=copy.c
struct s { int x; };
int f(int c) {
    struct s v;
    struct s w;
    v.x = 1;
    w.x = 2;
    struct s *p = 0;
    *p = c ? v : w;
    return 5;
}
```

```click
verifying "copy.c";

int32 f(int32 c) {
    ensures result == 5;
}
```

```expect
fail: invalid memory access
```

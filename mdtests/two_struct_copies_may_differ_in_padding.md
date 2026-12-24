# Two struct copies may differ in padding

A struct assignment need not carry the source's padding across
(C11 6.2.6.1p6), so the same padding byte of the two objects may differ.

```c filename=copy.c
struct s { char c; int i; };
int same(struct s *to, struct s *from) {
    *to = *from;
    return ((unsigned char *)(void *)to)[1] == ((unsigned char *)(void *)from)[1];
}
```

```click
verifying "copy.c";
int32 same(struct s* to, struct s* from) {
    owns *to;
    owns *from;
    ensures result == 1;
}
```

```expect
fail: `ensures result == 1` failed
```

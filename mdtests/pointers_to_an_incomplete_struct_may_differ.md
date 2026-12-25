# two pointers to an incomplete struct may point to different objects

`struct s` has no body here, so its size is unknown. Nothing makes the two
arguments equal.

```c filename=same.c
struct s;
int same(struct s *a, struct s *b) { return a == b; }
```

```click
verifying "same.c";
int32 same(struct s* a, struct s* b) {
    ensures result == 1;
}
```

```expect
fail: unclosed goal
```

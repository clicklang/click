# Snapshots of two members are not equal

A snapshot leaves out the bounds of the pointer that names it, not its address:
`x` and `y` are different bytes of one object.

```c filename=pair.c
struct pair {
    int x;
    int y;
};

void nothing(struct pair *p) {
}
```

```click
verifying "pair.c";

void nothing(struct pair *p) {
    views *p;
    ensures representation((&p->x as Pointer) as (uint8*), 0u64, 4u64)
        == representation((&p->y as Pointer) as (uint8*), 0u64, 4u64);
}
```

```expect
fail: unclosed goal
```

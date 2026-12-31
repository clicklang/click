# `container_of` with only the member held is refused

The held `*n` says nothing of the eight bytes before it.

```c filename=container_of_with_only_the_member_held_is_refused.c
struct link { struct link *next; };
struct item { long key; struct link link; };
long key(struct link *n) {
    struct item *it = (struct item *)(void *)((char *)(void *)n - 8);
    return it == it;
}
```

```click
verifying "container_of_with_only_the_member_held_is_refused.c";

int64 key(struct link* n) {
    owns *n;
    ensures result == 1;
}
```

```expect
fail: pointer arithmetic left
```

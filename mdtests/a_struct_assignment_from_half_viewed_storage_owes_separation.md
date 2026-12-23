# A struct assignment owes separation from a source it half owns

`*p` is `m[0]`, held by a view, and `m[1]`, which the function owns and the
assignment also writes. The two objects overlap in part, so the assignment
is undefined (C11 6.5.16.1p3). That the write is apart from every view does
not cover the owned half.

```c filename=half.c
struct pair { int a; int b; };
int f(int *m) {
    struct pair *p = (struct pair *)(void *)m;
    struct pair *q = (struct pair *)(void *)(m + 1);
    *q = *p;
    return 0;
}
```

```click
verifying "half.c";
int32 f(int32* m) {
    views m[0..1];
    owns m[1..3];
    ensures true;
}
```

```expect
fail: struct assignment between partially overlapping objects
```

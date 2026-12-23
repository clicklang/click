# A resource may hold an empty view of memory its context owns

A view of no cells names no memory, so nothing the function writes or frees can
make it stale.

```c filename=main.c
int whole(int* p, unsigned long a) {
    return 1;
}

int none(int* p, int* q) {
    *p = 1;
    *q = 2;
    return *p;
}
```

```click filename=main.click
resource buf(p: int32*, a: uint64) {
    views p[a..a];
}

resource prefix(p: int32*, q: int32*, n: int32) {
    owns *p;
    views q[0..n];
}

verifying "main.c";

int32 whole(int32* p, uint64 a) {
    requires a <= 10u64;
    ensures result == 1;
} by {
    fold(buf(p, a));
    unfold(buf(p, a));
    step();
    close();
}

int32 none(int32* p, int32* q) {
    owns *p;
    owns *q;
    ensures result == 1;
} by {
    step();
    fold(prefix(p, q, 0));
    unfold(prefix(p, q, 0));
    step();
    step();
    close();
}
```

```expect
pass
```

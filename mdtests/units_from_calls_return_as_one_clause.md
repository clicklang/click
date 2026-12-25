# Units that calls produced return as one clause

Each `put` hands over one `box(0)`. Two of them are `2 of box(0)`.

```c filename=run.c
void put(int *p) { }
void run(int *a, int *b) { put(a); put(b); }
```

```click
resource blk(p: int32*) { owns allocation(p, 4); owns *p; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }

verifying "run.c";

void put(int32* p) {
    consumes allocation(p, 4);
    consumes *p;
    produces box(0);
} by {
    fold(blk(p));
    fold(box(0));
    step_until(function.exit);
    close();
}

void run(int32* a, int32* b) {
    consumes allocation(a, 4);
    consumes *a;
    consumes allocation(b, 4);
    consumes *b;
    produces 2 of box(0);
}
```

```expect
pass
```

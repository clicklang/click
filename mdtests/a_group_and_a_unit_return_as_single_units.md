# A group and a unit return as single units

Two units come in together and `put` makes a third. All three go back.

```c filename=run.c
void put(int *p) { }
void run(int *a) { put(a); }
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

void run(int32* a) {
    consumes allocation(a, 4);
    consumes *a;
    consumes 2 of box(0);
    produces box(0);
    produces box(0);
    produces box(0);
}
```

```expect
pass
```

# A lost unit beside a group is a leak

Three blocks are held, two together and one alone. The two that go back
answer for two of them, not for the group and the single one both.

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
}
```

```expect
fail: live allocation obligation was neither returned nor freed
```

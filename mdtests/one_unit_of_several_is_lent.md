# One unit of several is lent to a call

`one` borrows one of the two units and gives it back.

```c filename=run.c
void one(void) { }
void run(void) { one(); }
```

```click
resource blk(p: int32*) { owns allocation(p, 4); owns *p; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }

verifying "run.c";

void one() { owns box(0); }

void run() { owns 2 of box(0); }
```

```expect
pass
```

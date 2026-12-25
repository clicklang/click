# A lost unit of several is a leak

Two blocks come in and one goes back.

```c filename=run.c
void run(void) { }
```

```click
resource blk(p: int32*) { owns allocation(p, 4); owns *p; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }

verifying "run.c";

void run() {
    consumes 2 of box(0);
    produces box(0);
}
```

```expect
fail: resource may still own a live allocation, and is neither returned nor unfolded
```

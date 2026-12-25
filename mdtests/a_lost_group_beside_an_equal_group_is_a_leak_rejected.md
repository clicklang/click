# A lost group beside an equal group is a leak

Two groups of two are held. The one that goes back answers for one group.

```c filename=run.c
void run(void) { }
```

```click
resource blk(p: int32*) { owns allocation(p, 4); owns *p; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }

verifying "run.c";

resource pair(k: int32, side: int32) { owns 2 of box(k); }

void run() {
    consumes pair(0, 1);
    consumes pair(0, 2);
    produces 2 of box(0);
} by {
    unfold(pair(0, 1));
    unfold(pair(0, 2));
    step_until(function.exit);
    close();
}
```

```expect
fail: resource may still own a live allocation, and is neither returned nor unfolded
```

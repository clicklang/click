# A call cannot view part of `a[i]` that it also borrows

`d[0..2]` and `d[1..3]` share `d[1]`. What is left of `a[0..2]` after the first
two cells of `a[i].x` are taken holds the rest of `a[i]`, but not that cell.

```c filename=member.c
struct p {
    int y;
    int x[4];
};

void overlapping(int *d);

void call_overlapping(struct p *a, unsigned long i) {
    overlapping(a[i].x);
}
```

```click
verifying "member.c";

extern void overlapping(int32* d) {
  owns d[0..2];
  views d[1..3];
  ensures true;
}

void call_overlapping(struct p* a, uint64 i) {
  requires i < 2u64;
  owns a[0u64..2u64];
  ensures true;
} by {
  step();
}
```

```expect
fail: overlaps a live borrow
```

# A call at a variable index cannot view a cell it also borrows

`d[0..2]` and `d[1..3]` share `d[1]`. What is left of `a[0..4]` after
`a[i..i + 2]` is taken starts at `a[i + 2]`, so nothing holds the shared cell.

```c filename=shift.c
void overlapping(int *d);

void call_overlapping(int *a, int i) {
    overlapping(a + i);
}
```

```click
verifying "shift.c";

extern void overlapping(int32* d) {
  owns d[0..2];
  views d[1..3];
  ensures true;
}

void call_overlapping(int32* a, int32 i) {
  requires 0 <= i;
  requires i < 2;
  owns a[0..4];
  ensures true;
} by {
  step();
}
```

```expect
fail: overlaps a live borrow
```

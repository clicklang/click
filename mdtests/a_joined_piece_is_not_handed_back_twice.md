# A piece joined after a call cannot supply a cell twice

The first range takes the joined piece up to `a[j + 1]`. Only that last cell is
left, so the second range cannot have `a[j]` again.

```c filename=pieces.c
void fill(int *d);

void first(int *a, int j) {
    fill(a);
}
```

```click
verifying "pieces.c";

extern void fill(int32* d) {
  owns d[0..1];
  ensures true;
}

void first(int32* a, int32 j) {
  requires 0 <= j;
  requires j < 2;
  owns a[0..j + 1];
  consumes (a + j)[1..2];
  produces a[j..j + 2];
  ensures true;
} by {
  step();
  step_until(function.exit);
}
```

```expect
fail: missing resource fact
```

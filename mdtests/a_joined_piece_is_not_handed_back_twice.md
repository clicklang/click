# A piece joined after a call cannot supply a cell twice

The call's cell rejoins the array, so the function holds `a[0..j + 1]` and the
cell after it. Both ranges it hands back have `a[j]`, so they cannot be separate.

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
fail: separate(memory(a[j..(j + 2)]), memory(a[0..(j + 1)]))
```

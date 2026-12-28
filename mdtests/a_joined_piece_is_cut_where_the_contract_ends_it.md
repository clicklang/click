# Pieces joined after a call are handed back as the contract splits them

The call takes `a[0]`, and what is left of `a[0..j + 1]` joins the cell beside
it into `a[1..j + 2]`. The contract returns the two ranges apart, so the first
ends inside that joined piece.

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
  owns (a + j)[1..2];
  ensures true;
} by {
  step();
  step_until(function.exit);
}
```

```expect
pass
```

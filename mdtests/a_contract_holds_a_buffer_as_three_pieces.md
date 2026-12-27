# A contract can hold a buffer as the pieces around one cell

Each piece states that its bytes can be read, and those byte counts are `int32`
products. Comparing one with a held range as if it were a 64-bit count stopped
the verifier with an internal error.

```c filename=pieces.c
void keep(int *a, int i) { }

void look(const int *a, int i) { }
```

```click
verifying "pieces.c";

void keep(int32* a, int32 i) {
  requires 0 <= i;
  requires i < 4;
  owns a[0..i];
  owns a[i..i + 1];
  owns a[i + 1..4];
  ensures true;
} by {
  step_until(function.exit);
}

void look(const int32* a, int32 i) {
  requires 0 <= i;
  requires i < 4;
  views a[0..i];
  views a[i..i + 1];
  views a[i + 1..4];
  ensures true;
} by {
  step_until(function.exit);
}
```

```expect
pass
```

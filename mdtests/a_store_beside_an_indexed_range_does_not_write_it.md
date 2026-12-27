# A store beside an indexed range does not write it

The false twin of
[a_store_writes_the_one_element_an_indexed_range_holds.md](a_store_writes_the_one_element_an_indexed_range_holds.md).

```c filename=t.c
void fill(int *p, int i, int j) { p[j] = 1; }
```

```click
resource cell(p: int32*, i: int32) {
    owns p[i..i + 1];
}

verifying "t.c";

void fill(int32* p, int32 i, int32 j) {
    consumes uninitialized(p[i..i + 1]);
    owns uninitialized(p[j..j + 1]);
    produces cell(p, i);
    requires 0 <= i;
    requires i < j;
    requires j < 100;
} by {
    step_until(function.exit);
    fold(cell(p, i));
    close();
}
```

```expect
fail: a body that may hold unwritten bytes holds them as `uninitialized(...)`
```

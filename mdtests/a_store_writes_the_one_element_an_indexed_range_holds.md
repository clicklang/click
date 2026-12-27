# A store writes the one element an indexed range holds

`p[i..i + 1]` is one element long whatever `i` is.

```c filename=t.c
void fill(int *p, int i, int j) { p[i] = 1; }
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
pass
```

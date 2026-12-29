# Unfolding through loaded equal pointers does not write their bytes

`z` is equal to `p` only through the pointers two cells hold. Naming the opened
cell must not count as writing it, and the read must not pass for want of a
direct equality.

```c filename=t.c
int f(int *p, int **pp, int **qq, int *z) { return *z; }
```

```click
resource cell(a: int32*) { owns uninitialized(*a); }
verifying "t.c";
int32 f(int32* p, int32** pp, int32** qq, int32* z) {
    requires pp[0] == p;
    requires qq == pp;
    requires z == qq[0];
    owns uninitialized(p[0..1]);
    owns pp[0..1];
    ensures result == result;
} by {
    fold(cell(z));
    unfold(cell(z));
    step_until(function.exit);
    close();
}
```

```expect
fail: read of uninitialized storage
```

# A range given by its start and length is separate from another object

The ends of a range are values of the C type, so state that the sum stays in
the array as such a value, `to_integer(i + n)`.

```c filename=t.c
int x[4];
int y[4];
int f(int i, int n) { return 0; }
```

```click
verifying "t.c";
int32 f(int32 i, int32 n) {
    requires 0 <= i;
    requires 0 <= n;
    requires i + n <= 4;
    ensures result == 0;
} by {
    have to_integer(i + n) <= 4 by { close(); }
    have to_integer(i) <= to_integer(i + n) by { close(); }
    have separate(memory(x[i..i + n]), memory(y[0..4])) by { close(); }
    step();
    close();
}
```

```expect
pass
```

# A borrowed call owes the bounds of a range it separates

`a[0..n]` can reach past `a`, where `b` may start.

```c filename=borrowed.c
int32 a[1];
int32 b[1];
int32 read(int32 n) { return a[0]; }
int32 caller(int32 n) { return read(n); }
```

```click
verifying "borrowed.c";
int32 read(int32 n) {
    views a[0..1];
    requires separate(memory(a[0..n]), memory(b[0..1]));
    ensures result == a[0];
}
int32 caller(int32 n) {
    views a[0..1];
    requires 0 <= n;
    ensures result == a[0];
}
```

```expect
fail: unproved obligation: `separate(memory(a[0..n]), memory(b[0..1]))`
```

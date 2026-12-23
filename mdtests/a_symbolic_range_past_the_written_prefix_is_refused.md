# A symbolic range that reaches past the written prefix is refused

`p[0..n]` is written and `p[n..m]` is not. A callee may not be handed all of
`p[0..m]` as initialized memory.

```c filename=past_prefix.c
int32 at(int32 *p, int32 i, int32 m) { return p[i]; }
int32 past(int32 *p, int32 n, int32 m) { return at(p, n, m); }
```

```click
verifying "past_prefix.c";

int32 at(int32* p, int32 i, int32 m) {
    requires 0 <= i and i < m;
    views p[0..m];
    ensures result == p[i];
}
int32 past(int32* p, int32 n, int32 m) {
    requires 0 < n and n < m and m < 1000;
    owns p[0..n];
    owns uninitialized(p[n..m]);
    ensures result == result;
}
```

```expect
fail: holds its range as initialized, but the caller has not initialized every byte of it
```

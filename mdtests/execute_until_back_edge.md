# Finish a loop preservation region

`loop.back_edge` checks the remaining steps of the current preservation region.
It rejects early exits and leaves invariant and decreasing-measure checks to
the back edge, which closes each member with `close()`. It does not split branches.

```c filename=count.c
int32 count(int32 n) {
    int32 i;
    i = 0;
    while (i < n) { i = i + 1; }
    return i;
}
```

```click
verifying "count.c";
int32 count(int32 n) {
 requires 0 <= n and n <= 1000;
 ensures result == n;
} by {
 step_until(loop(0).entry);
 loop {
  decreases n-i;
  invariant 0 <= i and i <= n;
  maintain by {
   step_until(loop.back_edge);
   step_until(loop(0).back_edge);
  }
 }
}
```

```expect
pass
```

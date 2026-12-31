# Separation of distinct blocks needs range bounds

`a[0..n]` can reach past `a`, where `b` may start.

```c filename=separation_span_unbounded_goal_rejected.c
int32 a[1];
int32 b[1];
int32 identity(int32 n) { return n; }
```

```click
verifying "separation_span_unbounded_goal_rejected.c";
int32 identity(int32 n) {
    ensures separate(memory(a[0..n]), memory(b[0..1]));
}
```

```expect
fail: separate(memory(a[0..n]), memory(b[0..1]))
```

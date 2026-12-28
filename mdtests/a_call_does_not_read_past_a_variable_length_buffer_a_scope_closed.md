# A call does not read past a variable-length buffer a scope closed

`i` may be `c`, one past the end of what `buf(p, c)` owns.

```c filename=a_call_does_not_read_past_a_variable_length_buffer_a_scope_closed.c
int rd(const int *q);
int f(int *p, int c, int i) {
    p[2] = 1;
    return rd(p + i);
}
```

```click
verifying "a_call_does_not_read_past_a_variable_length_buffer_a_scope_closed.c";
resource buf(p: int32*, n: int32) { owns p[0..n]; }
extern int32 rd(const int32* q) {
    views q[0..1];
    ensures result == q[0];
}
int32 f(int32* p, int32 c, int32 i) {
    owns buf(p, c);
    requires 2 < c;
    requires 0 <= i;
    requires i <= c;
    ensures 0 == 0;
} by {
    with (buf(p, c)) { step(); }
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: cannot supply `views p[i]` at this call
```

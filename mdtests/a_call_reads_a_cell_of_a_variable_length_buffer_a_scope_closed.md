# A call reads a cell of a variable-length buffer a scope closed

`buf(p, c)` owns a range whose length is not known. The body opened for the call
after the scope is found for the cell just as it was at entry.

```c filename=a_call_reads_a_cell_of_a_variable_length_buffer_a_scope_closed.c
int rd(const int *q);
int f(int *p, int c) {
    p[2] = 1;
    return rd(p + 2);
}
```

```click
verifying "a_call_reads_a_cell_of_a_variable_length_buffer_a_scope_closed.c";
resource buf(p: int32*, n: int32) { owns p[0..n]; }
extern int32 rd(const int32* q) {
    views q[0..1];
    ensures result == q[0];
}
int32 f(int32* p, int32 c) {
    owns buf(p, c);
    requires 2 < c;
    ensures result == 1;
} by {
    with (buf(p, c)) { step(); }
    step();
    step_until(function.exit);
    close();
}
```

```expect
pass
```

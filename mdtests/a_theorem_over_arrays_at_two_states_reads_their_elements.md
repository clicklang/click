# A theorem over arrays at two states reads each element at its own state

Indexed reads follow their parameters, so the instance compares the entry
value with the current one.

```c filename=a_theorem_over_arrays_at_two_states_reads_their_elements.c
void w(int *p) { p[0] = 1; }
```

```click
verifying "a_theorem_over_arrays_at_two_states_reads_their_elements.c";

theorem flip(q: int32*, r: int32*) {
    requires q[0] != r[0];
    ensures r[0] != q[0] by { close(); }
}

void w(int32* p) {
    owns p[0..1];
    requires p[0] == 7;
    ensures p[0] != old(p[0]);
} by {
    step_until(function.exit);
    apply(flip(old(p), p));
    close();
}
```

```expect
pass
```

# A theorem over arrays at two states refuses a read that loses its state

The arguments name different states, so each read must follow its own
parameter. `q[0]` does. `*q` would read current memory.

```c filename=a_theorem_over_arrays_at_two_states_refuses_a_dereference.c
void w(int *p) { p[0] = 1; }
```

```click
verifying "a_theorem_over_arrays_at_two_states_refuses_a_dereference.c";

theorem same(q: int32*, r: int32*) { ensures q[0] == *q by { close(); } }

void w(int32* p) {
    owns p[0..1];
    requires p[0] == 7;
    ensures 0 == 1;
} by {
    step_until(function.exit);
    apply(same(old(p), p));
    close();
}
```

```expect
fail: the arguments of theorem `same` name arrays at different states, and its clause `q[0] == *q` has a read that would not follow its own argument
```

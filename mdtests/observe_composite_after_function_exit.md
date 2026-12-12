# Observe a folded composite after function exit

The return still holds the composite. Observing it makes its body fact
available to the closer, while keeping the composite folded.

```c filename=observe_composite_after_function_exit.c
int f(int *p) { return p[0]; }
```

```click
resource cell1(p: int32*) {
    owns p[0..1];
    fact p[0] >= 0;
}

verifying "observe_composite_after_function_exit.c";

int32 f(int32* p) {
    owns cell1(p);
    ensures result >= 0;
} by {
    step_until(function.exit);
    observe((cell1(p)));
    close();
}
```

```expect
pass
```

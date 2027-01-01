# A resource is observed again after a loop that opened it

The body opens `pair(p)` and the `cell(p)` inside it through the views it was
given, and those views stay in the loop. The function still owns `pair(p)`, so
`observe` shows `p[0]` again.

```c filename=a_resource_is_observed_again_after_a_loop_that_opened_it.c
int f(int *p, int *d) {
    int k;
    int x;
    x = 0;
    k = 0;
    while (k < 1) {
        x = p[0];
        break;
    }
    return p[0] - x;
}
```

```click
verifying "a_resource_is_observed_again_after_a_loop_that_opened_it.c";
resource cell(p: int32*) { owns p[0..1]; }
resource pair(p: int32*) { owns cell(p); owns p[1..2]; }

int32 f(int32* p, int32* d) {
  owns pair(p);
  owns d[0..1];
  ensures result == 0;
} by {
  step(); step(); step(); step();
  loop {
    decreases 1 - k;
    invariant 0 <= k and k <= 1;
    owns d[0..1];
    initialize by close();
    maintain by { unfold(pair(p)); unfold(cell(p)); step(); step(); close(); }
  }
  observe(pair(p)); observe(cell(p));
  step_until(function.exit); close();
}
```

```expect
pass
```

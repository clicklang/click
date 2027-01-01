# A nested view opened in a loop does not outlive its resource

The loop declares only `d`. Its body may still read through `pair(p)`, which the
function keeps, and opens that view and the `cell(p)` inside it. Neither view
is the function's once the loop is left.

```c filename=a_nested_view_opened_in_a_loop_does_not_outlive_its_resource.c
void eat(int *p) {
    p[0] = 7;
}

int f(int *p, int *d) {
    int k;
    int x;
    x = 0;
    k = 0;
    while (k < 1) {
        x = p[0];
        break;
    }
    eat(p);
    return p[0] - x;
}
```

```click
verifying "a_nested_view_opened_in_a_loop_does_not_outlive_its_resource.c";
resource cell(p: int32*) { owns p[0..1]; }
resource pair(p: int32*) { owns cell(p); owns p[1..2]; }

void eat(int32* p) { consumes pair(p); } by { unfold(pair(p)); unfold(cell(p)); step_until(function.exit); close(); }
int32 f(int32* p, int32* d) {
  consumes pair(p);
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
  step_until(function.exit); close();
}
```

```expect
fail: missing resource fact `views p[0]`
```

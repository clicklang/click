# A view observed in a loop does not outlive its resource

`observe` exposes the view of `p[0]` as `unfold` does, and it ends with
`cell(p)` too.

```c filename=a_view_observed_in_a_loop_does_not_outlive_its_resource.c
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
verifying "a_view_observed_in_a_loop_does_not_outlive_its_resource.c";
resource cell(p: int32*) { owns p[0..1]; }
void eat(int32* p) { consumes cell(p); } by { unfold(cell(p)); step_until(function.exit); close(); }
int32 f(int32* p, int32* d) {
  consumes cell(p);
  owns d[0..1];
  ensures result == 0;
} by {
  step(); step(); step(); step();
  loop {
    decreases 1 - k;
    invariant 0 <= k and k <= 1;
    views cell(p);
    initialize by close();
    maintain by { observe(cell(p)); step(); step(); close(); }
  }
  step_until(function.exit); close();
}
```

```expect
fail: missing resource fact `views p[0]`
```

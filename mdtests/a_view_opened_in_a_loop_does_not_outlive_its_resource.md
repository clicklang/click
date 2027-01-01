# A view opened in a loop does not outlive its resource

The loop opens the view of `cell(p)` it was lent, reads `p[0]` and leaves by a
`break`. `eat` then consumes `cell(p)` and writes 7, so the function can no
longer read `p[0]`, and `p[0] - x` need not be 0.

```c filename=a_view_opened_in_a_loop_does_not_outlive_its_resource.c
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
verifying "a_view_opened_in_a_loop_does_not_outlive_its_resource.c";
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
    maintain by { unfold(cell(p)); step(); step(); close(); }
  }
  step_until(function.exit); close();
}
```

```expect
fail: missing resource fact `views p[0]`
```

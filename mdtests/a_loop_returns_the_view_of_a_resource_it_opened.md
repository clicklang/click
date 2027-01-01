# A loop returns the view of a resource it opened

The loop owns `slot(d, p)`, opens it and leaves by a `break`. The view of `p`
that `slot` holds comes back with `d[0]`, so the function can read `p[0]` and
close `slot` around both.

```c filename=a_loop_returns_the_view_of_a_resource_it_opened.c
int f(int *p, int *d) {
    int k;
    int x;
    x = 0;
    k = 0;
    while (k < 1) {
        x = p[0];
        d[0] = 3;
        break;
    }
    return p[0] - p[0];
}
```

```click
verifying "a_loop_returns_the_view_of_a_resource_it_opened.c";
resource slot(z: int32*, p: int32*) { owns z[0..1]; views p[0..1]; }

int32 f(int32* p, int32* d) {
  owns slot(d, p);
  ensures result == 0;
} by {
  step(); step(); step(); step();
  loop {
    decreases 1 - k;
    invariant 0 <= k and k <= 1;
    owns slot(d, p);
    initialize by close();
    maintain by { unfold(slot(d, p)); step(); step(); step(); close(); }
  }
  step(); fold(slot(d, p)); step_until(function.exit); close();
}
```

```expect
pass
```

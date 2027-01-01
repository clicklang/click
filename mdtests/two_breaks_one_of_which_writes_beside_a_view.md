# Two breaks, one of which writes beside a view

The store before the first `break` ends the view that `observe` gave of `cell(p)`.
The other exit still has it. Both own `cell(p)`, and the view is gone after the loop.

```c filename=two_breaks_one_of_which_writes_beside_a_view.c
int f(int *p, int *d, int n) {
    int k = 0;
    int x = 0;
    while (1) {
        if (k >= n) {
            d[0] = k;
            break;
        }
        x = p[0];
        if (x > 3)
            break;
        k = k + 1;
    }
    return 0;
}
```

```click
verifying "two_breaks_one_of_which_writes_beside_a_view.c";
resource cell(p: int32*) { owns p[0..1]; }

int32 f(int32* p, int32* d, int32 n) {
  requires 0 <= n;
  owns cell(p);
  owns d[0..1];
  ensures result == 0;
} by {
  step_until(loop(0).entry);
  loop {
    decreases n - k;
    invariant 0 <= k and k <= n;
    initialize by close();
    maintain by { observe(cell(p)); close(); }
  }
  step_until(function.exit); close();
}
```

```expect
pass
```

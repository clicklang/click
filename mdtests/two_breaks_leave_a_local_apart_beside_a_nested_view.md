# Two breaks leave a local apart beside a nested view

One exit reads into `x` and the other does not, so the joined state gives `x` a
value of its own. That is no store, and the view of `cell(c[0])`, whose range is
known only through `hold(c)`, is still there after the loop.

```c filename=two_breaks_leave_a_local_apart_beside_a_nested_view.c
int f(int **c, int *d, int n) {
    int k = 0;
    int x = 0;
    while (1) {
        if (k >= n) {
            x = c[0][0];
            break;
        }
        d[0] = k;
        break;
    }
    return 0;
}
```

```click
verifying "two_breaks_leave_a_local_apart_beside_a_nested_view.c";
resource cell(p: int32*) { owns p[0..1]; }
resource hold(c: int32**) { owns c[0..1]; owns cell(c[0]); }

int32 f(int32** c, int32* d, int32 n) {
  requires 0 <= n;
  consumes hold(c);
  owns d[0..1];
  ensures result == 0;
} by {
  step_until(loop(0).entry);
  observe(hold(c));
  observe(cell(c[0]));
  loop {
    decreases n - k;
    invariant 0 <= k and k <= n;
    owns d[0..1];
    initialize by close();
    maintain by { observe(hold(c)); observe(cell(c[0])); close(); }
  }
  step_until(function.exit); close();
}
```

```expect
pass
```

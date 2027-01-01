# Two breaks keep an owned resource the loop never reads

The exits disagree on `x`. The function owns `cell(p)` at both, with the same
view of what it holds.

```c filename=two_breaks_keep_an_owned_resource_the_loop_never_reads.c
int f(int *p, int *d, int n) {
    int k;
    int x;
    x = 0;
    k = 0;
    while (1) {
        if (k >= n)
            break;
        x = d[0];
        if (x > 3)
            break;
        k = k + 1;
    }
    return 0;
}
```

```click
verifying "two_breaks_keep_an_owned_resource_the_loop_never_reads.c";
resource cell(p: int32*) { owns p[0..1]; }

int32 f(int32* p, int32* d, int32 n) {
  owns cell(p);
  owns d[0..1];
  requires 0 <= n;
  ensures result == 0;
} by {
  step_until(loop(0).entry);
  loop {
    decreases n - k;
    invariant 0 <= k and k <= n;
    views d[0..1];
    initialize by close();
    maintain by { close(); }
  }
  step_until(function.exit); close();
}
```

```expect
pass
```

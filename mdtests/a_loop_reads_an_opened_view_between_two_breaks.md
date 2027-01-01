# A loop reads an opened view between two breaks

The exits disagree on `x`, and both leave the opened view in the loop. They hold
the same resources.

```c filename=a_loop_reads_an_opened_view_between_two_breaks.c
int f(int *p, int *d, int n) {
    int k;
    int x;
    x = 0;
    k = 0;
    while (1) {
        if (k >= n)
            break;
        x = p[0];
        if (x > 3)
            break;
        k = k + 1;
    }
    return 0;
}
```

```click
verifying "a_loop_reads_an_opened_view_between_two_breaks.c";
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
    views cell(p);
    initialize by close();
    maintain by { unfold(cell(p)); close(); }
  }
  step_until(function.exit); close();
}
```

```expect
pass
```

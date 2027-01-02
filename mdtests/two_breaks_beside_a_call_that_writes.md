# Two breaks beside a call that writes

The call between the breaks writes `d[0]`, so only one exit follows it. The
function owns `cell(p)` at both, with the same view of what it holds.

```c filename=two_breaks_beside_a_call_that_writes.c
void wr(int *d);

int f(int *p, int *d, int n) {
    int k;
    int x;
    x = 0;
    k = 0;
    while (1) {
        if (k >= n)
            break;
        wr(d);
        x = d[0];
        if (x > 3)
            break;
        k = k + 1;
    }
    return 0;
}
```

```click
verifying "two_breaks_beside_a_call_that_writes.c";
resource cell(p: int32*) { owns p[0..1]; }
extern void wr(int32* d) { owns d[0..1]; }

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
    owns d[0..1];
    initialize by close();
    maintain by { close(); }
  }
  step_until(function.exit); close();
}
```

```expect
pass
```

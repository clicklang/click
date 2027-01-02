# Two breaks do not join when one gave a resource away

Only the first break still holds `cell(p)` and the view of `p[0]` under it. The
state after the loop cannot claim either.

```c filename=two_breaks_do_not_join_when_one_gave_a_resource_away.c
void wr(int *d);
void eat(int *p);

int f(int *p, int *d, int n) {
    int k;
    int x;
    x = 0;
    k = 0;
    while (1) {
        if (k >= n)
            break;
        wr(d);
        eat(p);
        x = d[0];
        break;
    }
    return p[0] - p[0];
}
```

```click
verifying "two_breaks_do_not_join_when_one_gave_a_resource_away.c";
resource cell(p: int32*) { owns p[0..1]; }
extern void wr(int32* d) { owns d[0..1]; }
extern void eat(int32* p) { consumes cell(p); }

int32 f(int32* p, int32* d, int32 n) {
  consumes cell(p);
  owns d[0..1];
  requires 0 <= n;
  ensures result == 0;
} by {
  step_until(loop(0).entry);
  loop {
    decreases n - k;
    invariant 0 <= k and k <= n;
    owns cell(p);
    owns d[0..1];
    initialize by close();
    maintain by { close(); }
  }
  step_until(function.exit); close();
}
```

```expect
fail: loop exits reach different states
```

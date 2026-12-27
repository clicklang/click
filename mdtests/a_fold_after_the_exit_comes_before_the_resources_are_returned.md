# A fold after the exit comes before the resources are returned

A proof can put back what it unfolded after the function's exit. A `have`
between the two folds does not return the resources to the caller early: the
outer fold still finds the inner resource. A `close()` before a fold still
reads the returned resources.

```c filename=a_fold_after_the_exit_comes_before_the_resources_are_returned.c
void set_second(int *p, int *a, int x) { a[1] = x; }
void set_first(int *p, int x) { p[0] = x; }
void closed_first(int *p, int x) { p[0] = x; }
```

```click
verifying "a_fold_after_the_exit_comes_before_the_resources_are_returned.c";

resource slot(o: int32*, a: int32*, n: int32) {
  owns o[0..n];
  forall (k: int32) where 0 <= k and k < n { if o[k] == 0 { owns a[k..k + 1]; } }
}

resource cell(p: int32*) { owns p[0..1]; }
resource two(p: int32*) { owns cell(p); owns p[1..2]; }

void set_second(int32* p, int32* a, int32 x) {
  requires x > 0;
  requires p[1] == 0;
  owns slot(p, a, 4);
  ensures x > 0;
} by {
  unfold(slot(p, a, 4));
  unfold(slot(p, a, 4)[1]);
  step();
  step_until(function.exit);
  fold(slot(p, a, 4)[1]);
  have x > 0 by { close(); }
  fold(slot(p, a, 4));
  close();
}

void set_first(int32* p, int32 x) {
  requires x > 0;
  owns two(p);
  ensures x > 0;
} by {
  unfold(two(p));
  unfold(cell(p));
  step();
  step_until(function.exit);
  fold(cell(p));
  have x > 0 by { close(); }
  fold(two(p));
  close();
}

void closed_first(int32* p, int32 x) {
  requires x > 0;
  owns cell(p);
  ensures x > 0;
} by {
  unfold(cell(p));
  step();
  step_until(function.exit);
  close();
  have x > 0 by { close(); }
  fold(cell(p));
  close();
}
```

```expect
pass
```

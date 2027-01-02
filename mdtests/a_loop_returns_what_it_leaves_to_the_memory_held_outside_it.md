# A loop returns what it leaves to the memory held outside it

`first` owns part of `p` in its loop, and `take` hands back two of those
elements unwritten. After the loop the function still owns `q` and the rest of
`p`, and a second loop runs on what the first one left.

```c filename=t.c
void take(int *q, int n);
void give(int *q);

int first(int *p, int *q) {
    int k;
    k = 0;
    while (k < 1) {
        take(p + 1, 2);
        k = k + 1;
    }
    p[5] = 1;
    q[0] = 1;
    k = 0;
    while (k < 2) {
        p[0] = 1;
        k = k + 1;
    }
    return q[0];
}

int leaves(int *p, int *q) {
    int k;
    k = 0;
    while (k < 1) {
        give(p + 1);
        break;
    }
    p[0] = 1;
    q[0] = 1;
    return p[0] + q[0];
}
```

```click
verifying "t.c";

extern void take(int32* q, int32 n) {
  requires 0 <= n;
  consumes q[0..n];
  produces uninitialized(q[0..n]);
}

extern void give(int32* q) { consumes q[0..2]; }

int32 first(int32* p, int32* q) {
  consumes p[0..6];
  owns q[0..1];
  produces uninitialized(p[0..6]);
  ensures result == 1;
} by {
  step();
  step();
  loop {
    decreases 1 - k;
    invariant 0 <= k and k <= 1;
    owns p[0..4];
    initialize by close();
    maintain by { step(); step(); close(); }
  }
  step();
  step();
  step();
  loop {
    decreases 2 - k;
    invariant 0 <= k and k <= 2;
    invariant q[0] == 1;
    initialize by close();
    maintain by { step(); step(); close(); }
  }
  step_until(function.exit);
  close();
}

int32 leaves(int32* p, int32* q) {
  consumes p[0..6];
  owns q[0..1];
  ensures result == 2;
} by {
  step();
  step();
  loop {
    decreases 1 - k;
    invariant 0 <= k and k <= 1;
    owns p[0..6];
    initialize by close();
    maintain by { step(); step(); close(); }
  }
  step_until(function.exit);
  close();
}
```

```expect
pass
```

# A loop does not return memory its body gave away

The body gives `p[1..3]` away before it leaves. The function gets back only what
is left, beside the `q` it held throughout.

```c filename=t.c
void give(int *q);

int f(int *p, int *q) {
    int k;
    k = 0;
    while (k < 1) {
        give(p + 1);
        break;
    }
    q[0] = 1;
    p[2] = 1;
    return 0;
}
```

```click
verifying "t.c";

extern void give(int32* q) { consumes q[0..2]; }

int32 f(int32* p, int32* q) {
  consumes p[0..6];
  owns q[0..1];
  ensures result == 0;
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
fail: missing resource fact `owns p[2]`
```

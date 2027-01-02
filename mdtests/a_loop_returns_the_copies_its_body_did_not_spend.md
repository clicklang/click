# A loop returns the copies its body did not spend

Of five equal copies the loop takes three and spends one. The function holds four
afterwards: two that the loop never had, and two that it gave back.

```c filename=t.c
void spend(int n);

int f(int *p) {
    int k;
    k = 0;
    while (k < 1) {
        spend(3);
        break;
    }
    spend(3);
    spend(3);
    spend(3);
    spend(3);
    return 0;
}
```

```click
verifying "t.c";

abstract resource fd(n: int32);

extern void spend(int32 n) { consumes fd(n); }

int32 f(int32* p) {
  consumes fd(3);
  consumes fd(3);
  consumes fd(3);
  consumes fd(3);
  consumes fd(3);
  ensures result == 0;
} by {
  step();
  step();
  loop {
    decreases 1 - k;
    invariant 0 <= k and k <= 1;
    owns fd(3);
    owns fd(3);
    owns fd(3);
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

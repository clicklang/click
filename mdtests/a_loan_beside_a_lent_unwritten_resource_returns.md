# A loan beside a lent unwritten resource returns

Only `q` is lent on in the loop. The borrowed `p` is held apart from it.

```c filename=a_loan_beside_a_lent_unwritten_resource_returns.c
void hr(int *p);
void mm(int *p, int *q) { int j; j = 0; while (j < 2) { hr(q); j = j + 1; } }
```

```click
verifying "a_loan_beside_a_lent_unwritten_resource_returns.c";
resource Raw(p: int32*) { owns uninitialized(p[0..1]); }
extern void hr(int32* p) { owns Raw(p); }
void mm(int32* p, int32* q) { owns uninitialized(p[0..1]); owns Raw(q); } by {  step_until(loop(0).entry); loop { decreases 2 - to_integer(j); invariant 0 <= j and j <= 2; owns Raw(q); initialize by close(); maintain by { step(); step(); close(); } }  step_until(function.exit); close(); }
```

```expect
pass
```

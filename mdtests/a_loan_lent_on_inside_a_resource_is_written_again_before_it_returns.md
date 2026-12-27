# A loan lent on inside a resource is written again before it returns

`mm` borrows `p`, folds it into `Raw`, and lends that to `hr`, which may leave the
bytes unwritten. The caller of `mm` would go on reading what it wrote before.

```c filename=a_loan_lent_on_inside_a_resource_is_written_again_before_it_returns.c
void hr(int *p);
void mm(int *p) { hr(p); }
```

```click
verifying "a_loan_lent_on_inside_a_resource_is_written_again_before_it_returns.c";
resource Raw(p: int32*) { owns uninitialized(p[0..1]); }
extern void hr(int32* p) { owns Raw(p); }
void mm(int32* p) { owns uninitialized(p[0..1]); } by { fold(Raw(p)); step(); unfold(Raw(p)); step_until(function.exit); close(); }
```

```expect
fail: write them again before returning
```

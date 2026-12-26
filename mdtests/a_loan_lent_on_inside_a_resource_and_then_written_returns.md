# A loan lent on inside a resource and then written returns

The store after the unfold writes every byte `hr` may have left unwritten.

```c filename=a_loan_lent_on_inside_a_resource_and_then_written_returns.c
void hr(int *p);
void mm(int *p) { hr(p); *p = 3; }
```

```click
verifying "a_loan_lent_on_inside_a_resource_and_then_written_returns.c";
resource Raw(p: int32*) { owns uninitialized(p[0..1]); }
extern void hr(int32* p) { owns Raw(p); }
void mm(int32* p) { owns uninitialized(p[0..1]); } by { fold(Raw(p)); step(); unfold(Raw(p)); step(); step_until(function.exit); close(); }
```

```expect
pass
```

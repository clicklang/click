# After #8073, a join with `owns` in `ensuring` loses an owned cell known under an equal name

Verifies on 1c95464bd5; refused on d545e94b95: "missing resource fact `owns p[0]`" at `*p = 1`.

```c
void f(int *p, int *q, int n) { *p = 1; }
```
```click
spec enum Tr { E, N, }
resource tr() { field m: Tr; }
void f(int32* p, int32* q, int32 n) {
  owns *q; owns u: tr(); requires p == q; ensures *p == 1;
} by {
  match u.m ensuring { owns u: tr(); } { Tr::E => { }, Tr::N => { }, }
  step_until(function.exit); close();
}
```

Likely cause (session 19, from the code): `merge_interface_execution_join` in
`src/surface/proof/proof_object/execution_joins.rs` does not call
`publish_memory_changes_from`, which the C branch path does. #8073 removed the
synchronization after every tactic that used to cover it.

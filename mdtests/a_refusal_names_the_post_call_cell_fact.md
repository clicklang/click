# A refusal names the post-call cell fact

After `clear(p)` writes zero, the caller holds the fact that its cell reads
zero at the call's effect state. The refusal names that recorded state in the
pure facts, so the diagnostic ties the zero to the value after the call. The
claim itself is false: the cell is zero, not positive.

```c filename=a_refusal_names_the_post_call_cell_fact.c
void clear(int32* p) { *p = 0; }
void caller(int32* p) { clear(p); }
```
```click
verifying "a_refusal_names_the_post_call_cell_fact.c";
void clear(int32* p) {
    owns p[0..1];
    requires p[0] > 0 or p[0] == 1;
    ensures p[0] == 0;
} by { step_until(function.exit); close(); close(); }
void caller(int32* p) {
    owns p[0..1];
    requires p[0] == 1;
    ensures p[0] > 0 or p[0] == 1;
} by { step_until(function.exit); close(); close(); }
```
```expect
fail: pure facts: [at(statement(0).effect, p[0]) == 0,
```

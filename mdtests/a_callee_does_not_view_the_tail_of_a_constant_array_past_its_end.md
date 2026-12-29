# A callee does not view the tail of a constant array past its end

The view has as many elements as `table`, but starts at the second one.

```c filename=a_callee_does_not_view_the_tail_of_a_constant_array_past_its_end.c
const int table[3] = {1, 2, 3};
int third(const int *p) { return p[2]; }
int run(void) { return third(table + 1); }
```

```click
verifying "a_callee_does_not_view_the_tail_of_a_constant_array_past_its_end.c";

int32 third(const int32* p) { views p[0..3]; ensures result == p[2]; }
int32 run() { ensures result == result; }
```

```expect
fail: missing resource fact `views
```

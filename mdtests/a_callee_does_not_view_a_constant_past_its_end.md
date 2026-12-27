# A callee does not view a file-scope constant past its end

`five` is one integer, and `second` reads the one behind it.

```c filename=a_callee_does_not_view_a_constant_past_its_end.c
const int five = 5;
int second(const int *p) { return p[1]; }
int run(void) { return second(&five); }
```

```click
verifying "a_callee_does_not_view_a_constant_past_its_end.c";

int32 second(const int32* p) { views p[0..2]; ensures result == p[1]; }
int32 run() { ensures result == result; }
```

```expect
fail: missing resource fact `views
```

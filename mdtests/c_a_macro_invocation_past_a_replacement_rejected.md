# a macro invocation past a replacement is refused

`NAME` expands to `h`, and the `(` after it invokes the macro `h`, so `f`
returns 4. Click refuses the spelling; it must not call the function `h`,
which returns 3.

```c filename=c_a_macro_invocation_past_a_replacement_rejected.c
static int h(int x) { return x; }
#define h(x) ((x) + 1)
#define NAME h

int f(void) { return NAME(3); }
```

```click
verifying "c_a_macro_invocation_past_a_replacement_rejected.c";

int f() { ensures result == 3; }
```

```expect
fail: macro `NAME` expands to the name of function-like macro `h`
```

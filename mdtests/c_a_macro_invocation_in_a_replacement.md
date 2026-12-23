# a macro invocation inside a replacement expands

The accepted twin of `c_a_macro_invocation_past_a_replacement_rejected.md`:
the replacement holds the whole invocation.

```c filename=c_a_macro_invocation_in_a_replacement.c
static int h(int x) { return x; }
#define h(x) ((x) + 1)
#define NAME(x) h(x)

int f(void) { return NAME(3); }
```

```click
verifying "c_a_macro_invocation_in_a_replacement.c";

int f() { ensures result == 4; }
```

```expect
pass
```

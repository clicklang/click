# A simple step names the cases of a conditional literal

`measure(c ? "abc" : "a")` has a length on each path. A written `step()` never
splits the proof, so it names the condition to split on, as it does for any
other statement with two cases. It does not report a missing `cstr_at`.

```c filename=a_simple_step_names_the_cases_of_a_conditional_literal.c
unsigned long measure(const char *s);

unsigned long f(int c)
{
	return measure(c ? "abc" : "a");
}
```

```click
import click::c::string;
verifying "a_simple_step_names_the_cases_of_a_conditional_literal.c";

extern uint64 measure(const char* s) {
    let n: uint64;
    views cstr_at(s, n);
    ensures result == n;
}

uint64 f(int32 c) {
    ensures result == 3u64 or result == 1u64;
} by {
    step();
    step();
    close();
}
```

```expect
fail: Split the proof on the case condition first, then step each case:
  if c == 0 {
```

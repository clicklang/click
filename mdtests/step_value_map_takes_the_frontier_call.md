# A call step takes its arguments from the call at the frontier

The conditional string argument is a C expression that the proof does not restate. Each branch gives the length to the same `measure` call at the frontier.

```c filename=out.c
unsigned long measure(const char *s);
unsigned long f(unsigned int flags) { return measure((flags & 1) ? "" : " "); }
```
```click
import click::c::string;
verifying "out.c";

extern uint64 measure(const char* s) {
    let n: uint64;
    views cstr_at(s, n);
    ensures result == n;
}

uint64 f(uint32 flags) {
    ensures result <= 1u64;
} by {
    if (flags & 1u32) != 0u32 {
        step(measure, { n: 0u64 });
        step_until(function.exit);
        close();
    } else {
        step(measure, { n: 1u64 });
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```

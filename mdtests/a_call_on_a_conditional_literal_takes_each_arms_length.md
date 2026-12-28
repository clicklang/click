# A call on a conditional literal takes each arm's length

`measure(c ? "abc" : "a")` views a different string on each path, so its value
parameter `n` is 3 on one and 1 on the other. The call has two successors, and
the implicit tail splits the proof on `c` before it, as it does for any other
undecided condition of one statement. Each case then has one length, which
expansion writes in that case's own call map.

Before, the planner kept one length for the whole statement. The second path
found another, and the call was refused for lack of a held `cstr_at`.

`two` takes two literals, one of them conditional, and `held` takes a string
the caller views on one path and a literal on the other. `written` splits the
proof itself.

```c filename=a_call_on_a_conditional_literal_takes_each_arms_length.c
unsigned long measure(const char *s);
unsigned long both(const char *s, const char *t);

unsigned long f(int c)
{
	return measure(c ? "abc" : "a");
}

unsigned long two(int c)
{
	return both(c ? "abc" : "a", "ab");
}

unsigned long held(int c, const char *p)
{
	return measure(c ? p : "abc");
}

unsigned long written(int c)
{
	return measure(c ? "abc" : "a");
}
```

```click
import click::c::string;
verifying "a_call_on_a_conditional_literal_takes_each_arms_length.c";

extern uint64 measure(const char* s) {
    let n: uint64;
    views cstr_at(s, n);
    ensures result == n;
}

extern uint64 both(const char* s, const char* t) {
    let n: uint64;
    let m: uint64;
    views cstr_at(s, n);
    views cstr_at(t, m);
    ensures result == n * 10u64 + m;
}

uint64 f(int32 c) {
    ensures c != 0 implies result == 3u64;
    ensures c == 0 implies result == 1u64;
}

uint64 two(int32 c) {
    ensures c != 0 implies result == 32u64;
    ensures c == 0 implies result == 12u64;
}

uint64 held(int32 c, const char* p) {
    let k: uint64;
    views cstr_at(p, k);
    ensures c != 0 implies result == k;
    ensures c == 0 implies result == 3u64;
}

uint64 written(int32 c) {
    ensures c != 0 implies result == 3u64;
} by {
    if c != 0 {
        step(measure, { n: 3u64 });
        step();
        close();
    } else {
        step(measure, { n: 1u64 });
        step();
        close();
    }
}
```

```expect
pass
```

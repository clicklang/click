# A conditional literal does not lend one arm's length to the other

The length of `"abc"` is no fact about the call that passes `"a"`.

```c filename=a_conditional_literal_does_not_lend_one_arms_length_to_the_other.c
unsigned long measure(const char *s);

unsigned long f(int c)
{
	return measure(c ? "abc" : "a");
}
```

```click
import click::c::string;
verifying "a_conditional_literal_does_not_lend_one_arms_length_to_the_other.c";

extern uint64 measure(const char* s) {
    let n: uint64;
    views cstr_at(s, n);
    ensures result == n;
}

uint64 f(int32 c) {
    ensures c == 0 implies result == 3u64;
}
```

```expect
fail: `ensures c == 0 implies result == 3u64` failed
```

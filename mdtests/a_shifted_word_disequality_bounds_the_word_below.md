# A shifted word's disequality bounds the word below

`(b >> 32) != 0u64` says a high bit of `b` is set, so `close()` proves
`4294967296u64 <= b` from it. The premise is the loop condition's fact,
a sign-agnostic 64-bit equality with `0u64`; its raised spelling must
read back as the same unsigned literal.

```c filename=a_shifted_word_disequality_bounds_the_word_below.c
unsigned long f(unsigned long b)
{
	while (b >> 32) {
		b = b / 1000;
	}
	return b;
}
```

```click
verifying "a_shifted_word_disequality_bounds_the_word_below.c";
uint64 f(uint64 b) {
    requires 1u64 <= b;
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        decreases b;
        invariant 1u64 <= b;
        initialize by close();
        maintain by {
            have (b >> 32) != 0u64;
            have 4294967296u64 <= b;
            let head = statement(0).statement(0).entry;
            step_until(loop.back_edge);
            have 4294967296u64 <= at(head, b);
            have 1u64 <= at(head, b) / 1000u64;
            have at(head, b) / 1000u64 < at(head, b);
            close();
        }
    }
}
```

```expect
pass
```

# A read at a loop-head index prints as written

A goal that reads `input` at the index `i` had at the loop head prints the
read as `input[at(loop(0).head, i)]`, text that parses and lowers to the same
read. The diagnostic printer used to write it as `*&input[...]`, which Click
refuses, because the space inside `at(...)` stopped it from collapsing `*&`.

```c filename=sum_two.c
unsigned int sum_two(const unsigned char *input)
{
	unsigned long i = 0;
	unsigned int h = 0;
	for (i = 0; i < 2; i++) {
		h = h + input[i];
	}
	return h;
}
```

```click
verifying "sum_two.c";
uint32 sum_two(const uint8 * const input) {
    views input[0..2];
    ensures to_integer(result) == to_integer(input[0]) + to_integer(input[1]);
} by {
    step_until(loop(0).entry);
    loop {
        decreases 2 - to_integer(i);
        invariant (i == 0u64 and h == 0u32) or (i == 1u64 and to_integer(h) == to_integer(input[0])) or (i == 2u64 and to_integer(h) == to_integer(input[0]) + to_integer(input[1]));
        maintain by {
            if i == 0u64 {
                have h == 0u32 by { close(); }
                step_until(loop.back_edge);
                have old(input[at(loop(0).head, i)]) == 7u8;
            } else {
                have i == 1u64 by { close(); }
                have to_integer(h) == to_integer(input[0]) by { close(); }
                step_until(loop.back_edge);
            }
        }
    }
    step_until(function.exit);
}
```

```expect
fail: goal: old(input[at(loop(0).head, i)]) == 7
```

Title: Find a separation stated about a pointer equal at one offset

Since #7985, a correct program that states `a + i == o[0] + i` can be refused, and a debug build stops on an internal assertion:

```c
void fill(unsigned char *q);
int f(unsigned char *a, unsigned char **o, unsigned long i) {
    unsigned char *s = o[0];
    fill(o[0]);
    return o[0] == s;
}
```
```click
extern void fill(uint8* q) { owns q[0..2]; }
int32 f(uint8* a, uint8** o, uint64 i) {
    views o[0..1];
    owns a[0..2];
    requires a + i == o[0] + i;
    ensures result == 1;
}
```

#7985 looks a separation up by the pair of blocks its two sides are in. It took the blocks of a pointer's related roots, and the other blocks of its equality class only when a wide range was stated somewhere. An equality at a shared offset makes two pointers equal without relating their roots, so the separation of `a[0..2]` from `o[0..1]` was not found. The lookup now always reads the class.

This never accepted a false program: a missing separation only refuses.

Design check
- Part: the lookup of stated separations in the kernel (fast)
- Why this part: every store and call asks which cells it leaves alone
- Fast: the blocks filed under the pointer's class, then one lookup per block pair, as before. #7985's scaling tests pass with their figures unchanged
- Slow: none
- Fact-stable: no term changes and no fact is added
- Failure: the existing messages

## Checked

- `a_loaded_pointer_equal_at_one_offset_keeps_its_cell_across_a_call.md` is new.
- 92 programs, ten ways of making two pointers equal with stores and calls: a debug build of master stops on 8, 6 of them correct. With the fix all 92 give the result from before #7985, and none of the 20 false ones is accepted.
- Small programs with calls cost at most 8 work units more (4,937 to 4,945; 111,451 to 111,459), the same at every size.
- The full gate on f328e8afd, Rust imports included: 11,180 unit tests and 5 of 5 fixture suites.
- cJSON: 33 of 33 proof files verify, 262,937,506 work units before and 262,937,601 after.
- Clippy.
- Not run: the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43LNUtoB9NnVu7s3e5U

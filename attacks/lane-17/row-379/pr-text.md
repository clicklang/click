Title: Return a function's resources to the caller as it was at entry

`click verify` could accept `ensures separate(buf(p), memory(a[0]))` although `buf(p)` owns `a[0]`.

```c
void f(struct s *p, int *a) { nop(); while (1) { nop(); break; } nop(); }
```

The proof opens `buf(p)` before the first step, with `p->d == a` and `p->n == 1`, and closes it again.

At a function's exit, Click puts the returned resources beside what the caller kept. It worked out what the caller kept from the state the body's execution began in. A resource opened before the first step is already open in that state, so its body counted as something the caller kept. The exit state then listed both `buf(p)` and `*p`, `p->d[0..1]` as separate owners, and `close()` read a separation from that.

The exit now uses the state the function was entered in, which the checked execution already keeps. This removes a parameter; it adds no work.

The nested form, where two buffers are swapped inside `with (buf(p)) { with (buf(q)) { ... } }`, also needs the fix for rows 313, 346 and 348 and stays accepted on master until that lands.

New test: `mdtests/an_exit_does_not_keep_a_body_opened_before_the_first_step.md`. Master accepts it.

## Testing

TO FILL IN when the gate has finished.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43LMvRHJGcx4yU2eeo3

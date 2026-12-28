# An open resource is not separate from its own body

`two(b)` contains `b[0..1]`. If it also counted as separate from it while its
body is open, `b[0..1]` would be separate from itself, `b != b` would follow,
and `g` would be proved to ensure `0 == 1`. No call is needed.

```c filename=own_body.c
int g(int *b) { b[0] = 1; return 0; }
```

```click
import click::separation;
verifying "own_body.c";
resource two(p: int32*) { owns p[0..2]; }
theorem apart(p: int32*, q: int32*) { requires separate(memory(p[0..1]), memory(q[0..1])); ensures p != q by { close(); } }
int32 g(int32* b) { owns two(b); ensures 0 == 1; } by {
 have contains(two(b), memory(b[0..2])) by { close(); }
 with (two(b)) {
  have separate(two(b), memory(b[0..1])) by { close(); }
  have contains(memory(b[0..1]), memory(b[0..1])) by { apply(separation::contains_refl(memory(b[0..1]))); }
  have contains(memory(b[0..2]), memory(b[0..1])) by { apply(separation::contains_subrange(b, 0 as int32, 2 as int32, 0 as int32, 1 as int32)); }
  have contains(two(b), memory(b[0..1])) by { apply(separation::contains_trans(two(b), memory(b[0..2]), memory(b[0..1]))); }
  have separate(memory(b[0..1]), memory(b[0..1])) by { apply(separation::separate_restrict(two(b), memory(b[0..1]), memory(b[0..1]), memory(b[0..1]))); }
  have b != b by { apply(apart(b, b)); }
  have 0 == 1 by { close(); }
  step(); }
 step_until(function.exit); close(); }
```

```expect
fail: could not establish `separate(two(b), memory(b[0..1]))`
```

# What a closed scope contains ends with the next write

The first scope closes over two cells of `q`. The second shrinks the resource
to one, so it no longer contains both.

```c filename=what_a_closed_scope_contains_ends_with_the_next_write.c
void shrink(int *p, int *q) { *p = 2; *p = 1; }
```

```click
verifying "what_a_closed_scope_contains_ends_with_the_next_write.c";

resource vec(p: int32*, q: int32*) { owns *p; owns q[0..*p]; }

void shrink(int32* p, int32* q) {
  requires *p == 2;
  consumes vec(p, q);
  ensures 0 == 0;
} by {
  with (vec(p, q)) { step(); have *p == 2 by { close(); } }
  have contains(vec(p, q), memory(q[0..2])) by { close(); }
  unfold(vec(p, q));
  step();
  fold(vec(p, q));
  have contains(vec(p, q), memory(q[0..2])) by { close(); }
  step_until(function.exit);
  close();
}
```

```expect
fail: could not establish `contains(vec(p, q), memory(q[0..2]))`
```

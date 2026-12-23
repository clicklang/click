# A printed ownership-boundary goal pastes back

`lending_a_folded_symbolic_range_names_the_boundary_to_prove.md` with the goal
its refusal prints, written as `have <goal> by close();`.

```c filename=lend_folded_range.c
void put(int *b, int *s, int n);

int f(int *buf, int *tmp, int n) {
    put(buf, tmp, n);
    return 0;
}
```

```click
resource run(p: int32*, n: int32) { owns p[0..n + 1]; }

verifying "lend_folded_range.c";

extern void put(int32 *b, int32 *s, int32 n) {
    requires 0 <= n and n < 100;
    views run(s, n);
}

int32 f(int32 *buf, int32 *tmp, int32 n) {
    requires 0 <= n and n < 100;
    owns run(tmp, n);
    owns buf[0..8];
    ensures result == 0;
} by {
    have separate(memory((tmp as (int32 *))[0..(n + 1)]), memory((buf as (int32 *))[0..8])) by close();
    step();
    step();
    close();
}
```

```expect
pass
```

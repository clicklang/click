# Lending a folded symbolic range names the boundary to prove

The call borrows `run(tmp, n)`, whose cells end at a symbolic index, while `f`
keeps `buf[0..8]`. That the two are separate is not established implicitly.
The refusal prints the goal, and
`a_printed_ownership_boundary_goal_pastes_back.md` states it as a `have`.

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
    // The boundary between `run(tmp, n)` and `buf[0..8]` is not stated here.
    step();
    step();
    close();
}
```

```expect
fail: separate(memory((tmp as (int32 *))[0..(n + 1)]), memory((buf as (int32 *))[0..8]))
```

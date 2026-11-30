# A family call can open a viewed resource at function exit

Both scopes select the same resource. The second scope requires the first
to restore it.

```c filename=with_view_at_return.c
int32 read(int32* p) { return 7; }
```

```click
verifying "with_view_at_return.c";

spec enum Pair { First(int32), Second(int32) }
resource cell() { field model: Pair; }
resource table(p: int32*) { views *p; fact *p == 7; }

int32 read(int32* p) {
    owns c: cell();
    views table(p);
    ensures *p == result;
} by {
    step_until(function.exit);
    with(table(p)) {
        match c.model ensuring { fact *p == 7; } {
            Pair::First(value) => { have *p == 7 by close(); },
            Pair::Second(value) => { have *p == 7 by close(); },
        }
    }
    with(table(p)) {
        have *p == result by close();
    }
    close();
}
```

```expect
pass
```

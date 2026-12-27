# a return after a join gives back owned memory under an equal name

The function takes `*q` and gives back `*p`, with `p == q`. The arms of the
proof `if` change the resources held before the function returns, and the
return is checked against the path's own facts.

```c filename=return_after_a_join_gives_back_memory_under_an_equal_name.c
void f(int *p, int *q, int *o, int n) {
    *o = 1;
}
```

```click
verifying "return_after_a_join_gives_back_memory_under_an_equal_name.c";

resource cell(o: int32*) { owns *o; }

void f(int32* p, int32* q, int32* o, int32 n) {
    owns cell(o);
    requires p == q;
    consumes *q;
    produces *p;
} by {
    unfold(cell(o));
    step();
    fold(cell(o));
    if n == 0 {
        unfold(cell(o));
        fold(cell(o));
    } else {
        unfold(cell(o));
        fold(cell(o));
    }
    step();
    close();
}
```

```expect
pass
```

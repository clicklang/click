# a C `if` keeps memory it owns under an equal name

The arms of the C `if` each open `cell(o)`, write it and close it. After the
arms rejoin, `p == q` still makes `*p` the owned `*q`.

```c filename=branch_join_keeps_memory_owned_under_an_equal_name.c
void f(int *p, int *q, int *o, int n) {
    if (n) {
        *o = 1;
    } else {
        *o = 2;
    }
    *p = 1;
}
```

```click
verifying "branch_join_keeps_memory_owned_under_an_equal_name.c";

resource cell(o: int32*) { owns *o; }

void f(int32* p, int32* q, int32* o, int32 n) {
    owns *q;
    owns cell(o);
    requires p == q;
    ensures *p == 1;
} by {
    branch {
        true => { unfold(cell(o)); step(); fold(cell(o)); }
        false => { unfold(cell(o)); step(); fold(cell(o)); }
    }
    step();
    step();
    close();
}
```

```expect
pass
```

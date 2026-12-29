# a proof `if` keeps memory it owns under an equal name

Both arms open and close `cell(o)`, which changes the resources held but not
`*q`. After the arms rejoin, `p == q` still makes `*p` the owned `*q`.

```c filename=proof_if_join_keeps_memory_owned_under_an_equal_name.c
void f(int *p, int *q, int *o, int n) {
    *p = 1;
}
```

```click
verifying "proof_if_join_keeps_memory_owned_under_an_equal_name.c";

resource cell(o: int32*) { owns *o; }

void f(int32* p, int32* q, int32* o, int32 n) {
    owns *q;
    owns cell(o);
    requires p == q;
    ensures *p == 1;
} by {
    if n == 0 {
        unfold(cell(o));
        fold(cell(o));
    } else {
        unfold(cell(o));
        fold(cell(o));
    }
    step();
    step();
    close();
}
```

```expect
pass
```

# unfolding one unit keeps the others

`unfold(pair(0))` takes one of the two units apart. The other is returned.

```c filename=unfolding_one_unit_keeps_the_others.c
int32 f() {
    return 0;
}
```

```click
abstract resource part(k: int32);
resource pair(k: int32) { owns part(k); }

verifying "unfolding_one_unit_keeps_the_others.c";

int32 f() {
    consumes 2 of pair(0);
    produces pair(0);
    produces part(0);
    ensures result == 0;
} by {
    unfold(pair(0));
    step();
    close();
}
```

```expect
pass
```

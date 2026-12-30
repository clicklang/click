# Observing a count of an uninitialized member gives no read

`count` is positive in the C branch, so `observe` shows a member's body. That
body says `uninitialized(*p)`, which does not let the C read `*p`. The plain
member is `observing_an_authorized_member_held_at_least_once_shows_its_body.md`.

```c filename=t.c
int first(int *p, int count) {
    if (count > 0) return *p;
    return 0;
}
```

```click
verifying "t.c";
authorized resource member(p: int32*) {
    owns uninitialized(*p);
}
int32 first(int32* p, int32 count) {
    requires 0 <= count;
    owns count of member(p);
    ensures 0 == 0;
} by {
    if (count > 0) {
        observe(count of member(p));
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
```

```expect
fail: uninit
```

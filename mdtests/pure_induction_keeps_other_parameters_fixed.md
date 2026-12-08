# pure induction keeps other theorem parameters fixed

The induction hypothesis varies only the named measure. Other theorem
parameters keep their current symbolic values.

```click
function add_after_countdown(n: int32, extra: int32) -> int32
    decreases n
{
    if n <= 0 { extra } else { add_after_countdown(n - 1, extra) }
}

theorem add_after_countdown_returns_extra(n: int32, extra: int32) {
    requires n >= 0;
    ensures add_after_countdown(n, extra) == extra by {
        let ih = induct(n);
        if n <= 0 {
            reveal(add_after_countdown(n, extra));
            rewrite(add_after_countdown(n, extra), if n <= 0 { extra } else { add_after_countdown(n - 1, extra) });
            deduce(n <= 0);
        } else {
            have 0 <= to_integer(n - 1);
            have to_integer(n - 1) < to_integer(n);
            apply(ih(n - 1));
            reveal(add_after_countdown(n, extra));
            rewrite(add_after_countdown(n, extra), if n <= 0 { extra } else { add_after_countdown(n - 1, extra) });
            rewrite(add_after_countdown(n - 1, extra), extra);
            close();
        }
    }
}
```

```expect
pass
```

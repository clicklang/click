# A partial join cannot strengthen the enclosing goal

The nested finish proves only the outer interface. The surviving path knows
`n != 0`, but the enclosing theorem must still cover `n == 0`.

```click
theorem no_leak(n: int32, m: int32) {
    ensures n != 0 or m != 0 by {
        if m == 0 ensuring { fact true; } then {
            if n == 0 { finish(); close(); } else {}
            have n != 0;
            finish();
            close();
        } else { finish(); close(); }
    }
}
```

```expect
fail: could not establish `n != 0 or m != 0`
```

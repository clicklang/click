# A break owes the loop's exit interface

The false-guard block is unreachable. The break still continues past the
loop, so it owes the interface.

```c filename=always_break.c
void always_break(int n) {
    while (1)
        break;
}
```

```click
verifying "always_break.c";

void always_break(int32 n) {
    ensures true;
} by {
    loop ensuring { fact n == 0; } {
        decreases 0;
        otherwise { have n == 0; }
    }
}
```

```expect
fail: `loop ensuring` did not establish fact `n == 0`
```

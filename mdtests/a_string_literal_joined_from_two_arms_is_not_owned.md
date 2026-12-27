# A pointer joined from two arms does not own the string literal

After the join the pointer no longer names the literal, so ownership kept there
would allow a store to it.

```c filename=a_string_literal_joined_from_two_arms_is_not_owned.c
int run(int c) {
    unsigned char *q;
    if (c) { q = (unsigned char *)"ab"; } else { q = (unsigned char *)"ab"; }
    q[0] = 7;
    return q[0];
}
```

```click
verifying "a_string_literal_joined_from_two_arms_is_not_owned.c";

int32 run(int32 c) { ensures result == 7; } by {
    step();
    branch ensuring { owns q[0..1]; } { true => { step(); }, false => { step(); } }
    step_until(function.exit);
    close();
}
```

```expect
fail: `branch ensuring` did not establish resource fact
```

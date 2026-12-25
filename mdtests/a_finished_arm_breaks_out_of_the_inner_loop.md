# A finished arm breaks out of the inner loop

After `finish()` the arm holds the inner loop's frame, so its `break` goes on to
the code after that loop. The arm inside the arm does the same.

```c filename=a_finished_arm_breaks_out_of_the_inner_loop.c
int32 f(int32 p) {
    while (true) {
        while (true) {
            if (p != 0) {
                if (p != 7) break;
                return 3;
            }
            return 1;
        }
        return 2;
    }
    return 0;
}
```

```click
verifying "a_finished_arm_breaks_out_of_the_inner_loop.c";

int32 f(int32 p) {
    ensures p == 0 implies result == 1;
    ensures p == 7 implies result == 3;
    ensures p != 0 and p != 7 implies result == 2;
} by {
    loop {
        decreases 1;
        maintain by {
            step();
            branch {
                true => {
                    finish();
                    branch {
                        true => { finish(); step(); step(); close(); }
                        false => { finish(); step(); close(); }
                    }
                }
                false => { finish(); step(); close(); }
            }
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```

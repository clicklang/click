# A loop's head names the state of an arbitrary pass

`loop(i).head` is the state at the head of an arbitrary pass of a loop
proved by its rule: the state its invariants describe, before its test.
After the loop it is the state the exit left from, so its values are the
exit's wherever the test changes nothing. Inside `maintain` it is the
start of the pass the proof checks.

```c filename=drain.c
int drain(int n) {
    while (n > 0) {
        n = n - 1;
    }
    return n;
}
```

```click
verifying "drain.c";
int drain(int n) {
    requires n >= 0;
    ensures result == 0;
} by {
    loop {
        decreases n;
        invariant n >= 0;
        maintain by {
            have n == at(loop(0).head, n) by close();
            have at(loop(0).head, n) > 0 by close();
            step();
            have n == at(loop(0).head, n) - 1 by close();
        }
    }
    have at(loop(0).head, n) >= 0 by close();
    have n == at(loop(0).head, n) by close();
}
```

```expect
pass
```

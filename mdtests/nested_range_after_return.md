# Range witnesses after return

```c filename=range.c
int32 value(int32 n) { return 0; }
```

```click
verifying "range.c";
int32 value(int32 n) {
    requires 0 < n;
    ensures (0..n).any(|i| { (i..n).any(|j| { j == result }) }) by {
        step_until(function.exit);
        witness(result, 0);
        close();
    }
}
```

```expect
pass
```

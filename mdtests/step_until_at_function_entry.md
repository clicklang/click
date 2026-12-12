# Step until function entry takes zero steps

```c filename=zero_step.c
int same(int x) { return x; }
```
```click
verifying "zero_step.c";
int same(int x) {
    ensures result == x;
} by {
    step_until(function.entry);
    let entry = function.entry;
    step_until(entry);
    step();
    close();
}
```

```expect
pass
```

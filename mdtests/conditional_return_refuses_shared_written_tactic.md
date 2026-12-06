# A conditional return
```c filename=conditional.c
int choose(int x) { return x < 0 ? -1 : 1; }
```
```click
verifying "conditional.c";
int choose(int x) {
    ensures result == -1 or result == 1;
} by {
    step();
    have result == -1 or result == 1;
    close();
}
```

```expect
fail: this tactic reaches more than one function outcome
```

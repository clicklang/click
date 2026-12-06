# A comparison return rejects a shared outcome tactic
```c filename=conditional.c
int choose(int x) { return x < 0; }
```
```click
verifying "conditional.c";
int choose(int x) {
    ensures result == 0 or result == 1;
} by {
    step();
    have result == 0 or result == 1;
    close();
}
```

```expect
fail: this tactic reaches more than one function outcome
```

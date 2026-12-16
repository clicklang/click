# A joining arm cannot discharge just one postcondition

The first postcondition is immediate. It still belongs to the continuation.

```c filename=id.c
int id(int x) { return x; }
```

```click
verifying "id.c";
int32 id(int32 x) {
    requires x > 0;
    ensures result == x;
    ensures result > 0;
} by {
    step();
    if x == 1 { close(); } else {}
    close();
}
```

```expect
fail: this joining arm has no goal for `close()`
```

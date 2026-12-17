# A private exit still owes the outer resource of nested scopes

```c filename=nested_private.c
int f(int x) { return x; }
```
```click
verifying "nested_private.c";
resource leaf() { field value: int32; }
resource box() { owns child: leaf(); }
int32 f(int32 x) {
    owns r: box();
    owns s: box();
    ensures result == x;
} by {
    with(r) {
        with(s) {
            if x == 0 { unfold(r.child); step(); } else {}
        }
    }
    step();
}
```

```expect
fail: fold requires an owned, folded child
```

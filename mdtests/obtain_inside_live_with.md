# Obtain a witness while a resource is open before return

```c filename=scope.c
int32 identity(int32 n) { return n; }
```

```click
verifying "scope.c";

resource leaf() { field tag: int32; }
resource container() { owns item: leaf(); }

int32 identity(int32 n) {
    requires exists (k: int32) { k < n };
    owns r: container();
    ensures result == n;
} by {
    with(r) {
        let k = obtain(exists (k: int32) { k < n });
        have k < n by close();
    }
    step();
}
```

```expect
pass
```

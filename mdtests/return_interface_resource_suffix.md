# Shared arms can restore resources after proving the interface

The witness and rewrite belong to the shared prefix. A nested private
exit inherits their evidence. The survivors rejoin after restoring the
resource and use the interface fact in the continuation.

```c filename=joined.c
int id(int x, int y, int z) { return x; }
```

```click
verifying "joined.c";
resource cell() { field model: int32; }

int32 id(int32 x, int32 y, int32 z) {
    requires x == y;
    requires exists (v: int32) { v == x };
    ensures result == x;
    owns r: cell();
} by {
    step();
    if x == 0 ensuring { fact result == y; } then {
        let k = obtain(exists (v: int32) { v == x });
        have k == x;
        rewrite(y, x);
        close();
        unfold(r);
        fold(r);
        if z == 1 { finish(); close(); } else {}
    } else {
        close();
    }
    have result == y;
    close();
}
```

```expect
pass
```

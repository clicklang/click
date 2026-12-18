# A local return arm can close its ensuring fact after restoring a child

The sibling finishes the contract. Inside the continuing arm the resource
scope opens before the split, so the local arms check their own interface.

```c filename=local.c
int read(int x, int flag) { return 7; }
```

```click
verifying "local.c";

resource leaf() { field model: int32; }
resource outer() { owns child: leaf(); }

int read(int x, int flag) {
    requires x == 1 or x == 2;
    owns r: outer();
    ensures result == 7;
} by {
    step();
    if flag == 0 {
        with(r) {
            cases ensuring { fact x > 0; } {
                x == 1 => { unfold(r.child); fold(r.child); close(); }
                x == 2 => { close(); }
            }
            have x > 0 by close();
        }
    } else { finish(); close(); }
    close();
}
```

```expect
pass
```

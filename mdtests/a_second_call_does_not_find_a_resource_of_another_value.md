# A second call does not find a resource named by another value

`callback(x)` returns `x + 1`, and only `Permit(x)` is held.

```c filename=joint.c
int32 invoke(int32 (*callback)(int32), int32 x) {
    return callback(callback(x));
}
```

```click
abstract resource Permit(x: int32);
contract int32 First(int32 x) { owns Permit(x); ensures result == x + 1; }
verifying "joint.c";
int32 invoke(int32 (*callback)(int32), int32 x) {
    requires First(callback);
    owns Permit(x);
    requires x < 100;
} by { step(First); }
```

```expect
fail: missing resource fact `owns Permit(statement(0).call(callback, 0).result)`
```

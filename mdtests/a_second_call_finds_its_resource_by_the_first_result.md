# A second call in one statement finds its resource by the first call's result

`callback(x)` returns a value equal to `x`, so the outer call's
`Permit(result)` is the held `Permit(x)`.

```c filename=joint.c
int32 invoke(int32 (*callback)(int32), int32 x) {
    return callback(callback(x));
}
```

```click
abstract resource Permit(x: int32);
contract int32 First(int32 x) { owns Permit(x); ensures result == x; }
verifying "joint.c";
int32 invoke(int32 (*callback)(int32), int32 x) {
    requires First(callback);
    owns Permit(x);
    ensures result == x;
} by { step(First); }
```

```expect
pass
```

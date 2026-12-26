# A second call finds its resource by the first call's result, and must name its contract

The first call returns a value equal to `x`, so the second call's
`Permit(result)` is the held `Permit(x)`: resources are filed by the equality
class of the value that names them. `step(First)` selects the contract of the
first call only, and both contracts then fit the second.

```c filename=joint.c
int32 invoke(int32 (*callback)(int32), int32 x) {
    return callback(callback(x));
}
```

```click
abstract resource Permit(x: int32);
contract int32 First(int32 x) { owns Permit(x); ensures result == x; }
contract int32 Second(int32 x) { owns Permit(x); ensures result == x; }
verifying "joint.c";
int32 invoke(int32 (*callback)(int32), int32 x) {
    requires First(callback);
    requires Second(callback);
    owns Permit(x);
    ensures result == x;
} by { step(First); }
```

```expect
fail: ambiguous callback resource transition; use step(Contract) to select one
```

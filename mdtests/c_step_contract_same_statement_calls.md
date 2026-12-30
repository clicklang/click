# A contract chosen for one call does not choose the next one's

The first call returns a value equal to `x`. Its owned `Permit(x)`, beside the view
that it supports, is one source for the second call's `Permit(result)`, so both
contracts fit that call. Naming `First` for the first call does not choose between
them. The exact-resource sibling fixture checks the same without the equality.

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

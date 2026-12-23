# An escaped pointer cannot expose an automatic object after function exit

The pointer value is stored through `out`, but the automatic object it points
to ends with the call. A postcondition must not read that ended lifetime.

```c filename=escaped_local_postcondition.c
void escaped_local_postcondition_rejected(int32** out) {
    int32 value = 5;
    *out = &value;
}
```

```click
verifying "escaped_local_postcondition.c";

void escaped_local_postcondition_rejected(int32** out) {
    owns *out;
    ensures (*out)[0] == 5;
}
```

```expect
fail: a local's lifetime ended in between
```

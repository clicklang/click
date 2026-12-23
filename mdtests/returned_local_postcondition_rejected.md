# A returned pointer cannot expose an automatic object after function exit

The automatic object ends with the call, which makes the returned pointer
indeterminate, so the `return` itself is refused. For an address that escapes
another way, see `escaped_local_postcondition_rejected.md`.

```c filename=returned_local_postcondition.c
int32* returned_local_postcondition_rejected() {
    int32 value = 5;
    return &value;
}

int32* return_input(int32* input) {
    return input;
}
```

```click
verifying "returned_local_postcondition.c";

int32* returned_local_postcondition_rejected() {
    ensures result[0] == 5;
}

int32* return_input(int32* input) {
    requires viewable(input[0..1]);
    ensures result[0] == input[0];
}
```

```expect
fail: use of a pointer to a local object whose lifetime has ended
```

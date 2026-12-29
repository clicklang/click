# A key-changing comparison fails the specification even with write permission

```c filename=changing.c
int changing(int *key, int target) {
    int original = *key;
    *key = 0;
    return original < target;
}
```

```click
verifying "changing.c";

contract int32 Stable(int32* key, int32 target) {
    owns *key;
    ensures result != 0 implies old(*key) < target;
    ensures *key == old(*key);
}

int32 changing(int32* key, int32 target) {
    owns *key;
    ensures result != 0 implies old(*key) < target;
    ensures *key == 0;
}

theorem stable() {
    ensures Stable(&changing) by {
        reveal(Stable(&changing));
        close();
    }
}
```

```expect
fail: key[0] == old(key[0])
```

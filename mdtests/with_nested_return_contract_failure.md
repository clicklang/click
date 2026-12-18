# A private exit from a returned scope still owes the contract

```c filename=nested_return_contract.c
int pick(int *p, int flag, int z) {
    return 5;
}
```

```click
verifying "nested_return_contract.c";

resource slot(p: int32*) {
    field model: int32;
    owns p[0..1];
}

int32 pick(int32* p, int32 flag, int32 z) {
    owns r: slot(p);
    ensures flag != 0 or z != 0;
} by {
    step();
    if z == 0 {
        with(r) {
            if flag == 0 ensuring { fact flag != 0; } then {
                finish();
                close();
            } else {}
            have flag != 0 by close();
        }
    } else {}
    close();
}
```

```expect
fail: `ensures flag != 0 or z != 0` failed
```

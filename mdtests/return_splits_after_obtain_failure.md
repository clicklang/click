# A finishing arm selected by an obtained witness still owes the contract

```c filename=returned_witness_failure.c
int pick(int flag, int z) { return 5; }
```

```click
verifying "returned_witness_failure.c";

int32 pick(int32 flag, int32 z) {
    requires exists (v: int32) { v == flag };
    ensures flag != 0 or z != 0;
} by {
    step();
    if z == 0 {
        let k = obtain(exists (v: int32) { v == flag });
        if k == 0 { finish(); close(); } else {}
        have k != 0 by close();
    } else {}
    close();
}
```

```expect
fail: `ensures flag != 0 or z != 0` failed
```

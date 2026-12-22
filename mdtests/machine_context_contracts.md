# Machine arithmetic can be stated directly in a specification

```c filename=machine_arithmetic_context.c
uint8 add_byte(uint8 x, uint8 y) { return x + y; }
unsigned long step(unsigned long state, unsigned long inc) {
    return state * 6364136223846793005UL + inc;
}
```

```click
verifying "machine_arithmetic_context.c";

uint8 add_byte(uint8 x, uint8 y) {
    let sum: uint8 = x + y;
    ensures result == (x + y : uint8);
    ensures sum == (x + y : uint8);
}

uint64 step(uint64 state, uint64 inc) {
    ensures result == (state * 6364136223846793005u64 + inc : uint64);
}
```

```expect
pass
```

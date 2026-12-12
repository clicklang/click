# Conditional constructors retain narrow calls when rewritten

Revealing the two constructors and selecting the nonempty arm leaves a
call inside the byte payload. Both the integer-only call and the call with
a Boolean argument must raise with their argument types intact.

```c filename=byte.c
int run(void) { return 0; }
```

```click
verifying "byte.c";

spec enum Value { Byte(uint8) }
function width(x: uint64) -> uint64 { x }
function low(x: uint64) -> uint8 { x as uint8 }
function select_byte(enabled: Bool, x: uint64) -> uint8 {
    if enabled { low(x) } else { 0u8 }
}
function first(x: uint64) -> Value {
    if 0u64 < width(x) { Value::Byte(low(x)) } else { Value::Byte(0u8) }
}
function second(x: uint64) -> Value {
    if 0u64 < width(x) { Value::Byte(select_byte(true, x)) } else { Value::Byte(0u8) }
}

tactic check_byte(x: uint32) {
    requires 0u64 < width(x as uint64);
    ensures first(x as uint64) == Value::Byte(low(x as uint64));
    ensures second(x as uint64) == Value::Byte(select_byte(true, x as uint64));
} by {
    have first(x as uint64) == Value::Byte(low(x as uint64)) by {
        reveal(first(x as uint64));
        close();
    }
    have second(x as uint64) == Value::Byte(select_byte(true, x as uint64)) by {
        reveal(second(x as uint64));
        close();
    }
}

int32 run() {
    ensures result == 0;
} by {
    check_byte(1u32);
    step_until(function.exit);
    close();
}
```

```expect
pass
```

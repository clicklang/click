# Arithmetic uses the names and types written in executes

```c filename=echo.c
uint8 echo(uint8 x) { return x; }
```

```click
verifying "echo.c";

theorem witness<T>(a: T, b: T) { ensures a == a; }

function first<T>(a: T, b: T) -> T { a }

contract uint8 Echo(uint8 arg) { ensures result == arg; }
uint8 echo(uint8 x) { ensures result == x; }

theorem echo_contract() executes echo(uint8 v) {
    ensures Echo(&echo) by {
        have type_of(first(v + 1, v)) == type(uint8);
        apply(witness(v, v + 1));
        step(echo);
        close();
    }
}
```

```expect
pass
```

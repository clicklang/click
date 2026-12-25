# A contract returning a string literal exits ordinarily

The entry state views the function's own string literals. The contract names
the literal it returns and reaches no population, so it takes the ordinary
exit. The caller views the callee's literal itself.

```c filename=string_literals_call.c
uint8* literal_source() {
    return "ok";
}

int32 read_literal() {
    uint8* message;
    message = literal_source();
    return message[1];
}
```

```click
target "x86_64-unknown-linux-gnu";
mode "kernel";
verifying "string_literals_call.c";

uint8* literal_source() {
    ensures result == literal_source.string_literal(0) as (uint8 *);
    ensures result[0] == 'o';
    ensures result[1] == 'k';
    ensures result[2] == '\0';
}

int32 read_literal() {
    ensures result == 'k';
}
```

```expect
pass
```

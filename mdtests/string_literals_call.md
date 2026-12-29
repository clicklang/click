# String literal storage survives a function call

The literal's bytes are never written and last for the whole program, so a
caller may read them. The callee's contract says which literal it returns. It
cannot produce the bytes as owned: the caller could then write them.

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

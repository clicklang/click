# A caller reads whichever string literal a function returned

The contract names both literals. The caller splits on which one it received.

```c filename=a_returned_choice_of_string_literals_is_read_by_the_caller.c
const unsigned char *text(int c) { return (const unsigned char *)(c ? "ab" : "cd"); }
int run(int c) {
    const unsigned char *p = text(c);
    return p[0];
}
```

```click
verifying "a_returned_choice_of_string_literals_is_read_by_the_caller.c";

const uint8* text(int32 c) {
    ensures result == text.string_literal(0) as (const uint8 *)
        or result == text.string_literal(1) as (const uint8 *);
}

int32 run(int32 c) { ensures result == 97 or result == 99; } by {
    step();
    let { result: r } = step(text);
    if r == "a_returned_choice_of_string_literals_is_read_by_the_caller.c"::text.string_literal(0) as (const uint8 *) {
        step_until(function.exit);
        close();
    } else {
        have r == "a_returned_choice_of_string_literals_is_read_by_the_caller.c"::text.string_literal(1) as (const uint8 *) by close();
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```

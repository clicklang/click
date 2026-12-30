# A displaced view cannot borrow an adjacent literal

The first literal has two bytes including its terminator. Its one-past
pointer can compare equal to the start of the next literal. That equality
does not extend the block selected by the argument of `tail`.

```c filename=literal.c
uint64 measured(const uint8 *arg) { return locate(arg, "a", "b"); }
```

```click
verifying "literal.c";

resource tail(p: const uint8*) {
    owns (p + 2)[0..1];
}

extern uint64 locate(const uint8* p, const uint8 *tag, const uint8 *tag2) {
    views tail(p);
    ensures result == 2u64;
}

uint64 measured(const uint8 *arg) {
    requires arg == (measured.string_literal(0) as (const uint8 *));
    requires arg + 2 == (measured.string_literal(1) as (const uint8 *));
    ensures result == 2u64;
} by { step(); step(); close(); }
```

```expect
fail: cannot supply `views tail(arg)`
```

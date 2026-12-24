# a contract refines an equal one that owns hidden memory

The target supplies the resources the source takes, so both contracts write the
same hidden cells, however each writes the two units of `r(1)`.

```c filename=a_contract_refines_an_equal_one_that_owns_hidden_memory.c
int32 peek(int32 *o) {
    return 0;
}
```

```click
verifying "a_contract_refines_an_equal_one_that_owns_hidden_memory.c";

resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource big(k: int32) { owns r(k); }

contract int32 Peek(int32* o) {
    owns r(0);
    owns 2 of r(1);
    owns big(0);
}

int32 peek(int32* o) {
    owns r(0);
    owns r(1);
    owns r(1);
    owns big(0);
} by {
    step_until(function.exit);
    close();
}

theorem peek_refines() {
    ensures Peek(&peek) by {
        reveal(Peek(&peek));
        close();
    }
}
```

```expect
pass
```

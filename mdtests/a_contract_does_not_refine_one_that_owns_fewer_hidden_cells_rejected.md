# a contract does not refine one that owns fewer hidden cells

`peek` takes two resources, and the target supplies one.

```c filename=a_contract_does_not_refine_one_that_owns_fewer_hidden_cells_rejected.c
int32 peek(int32 *o) {
    return 0;
}
```

```click
verifying "a_contract_does_not_refine_one_that_owns_fewer_hidden_cells_rejected.c";

resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource big(k: int32) { owns r(k); }

contract int32 Peek(int32* o) {
    owns r(0);
}

int32 peek(int32* o) {
    owns r(0);
    owns r(0);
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
fail: the target contract does not supply the resources required by the source contract
```

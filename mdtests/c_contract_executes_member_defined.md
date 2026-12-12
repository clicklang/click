# A contract's member-address clause matches the executed function's

`requires defined(&b->size);` names the member's own subobject. The contract
and the `executes` wrapper built from it must lower that clause to the same
address, one member step, so a function with the identical contract
establishes the named contract by execution.

```c filename=c_contract_executes_member_defined.c
struct box { int32 size; };
int32 accept(struct box* b) { return 0; }
```

```click
verifying "c_contract_executes_member_defined.c";

contract int32 Accept(struct box* b) {
    requires b != 0;
    requires defined(&b->size);
    ensures result == 0;
}

int32 accept(struct box* b) {
    requires b != 0;
    requires defined(&b->size);
    ensures result == 0;
}

theorem accept_accepts() executes accept(struct box* b) {
    ensures Accept(&accept) by {
        step(accept);
        close();
    }
}
```

```expect
pass
```

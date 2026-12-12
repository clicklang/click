# A contract's `&f` has the function's declared type

In a contract, `&compare` names the C function `compare` at the signature its
declaration gives it, the type the program's own `&compare` takes when a
typed callback field receives it. So it compares with a field that holds that
address: after `table->compare = &compare`, and after a load through
`&table` of a const callback table that a file-scope initializer filled.

```c filename=fa.c
struct callback_table {
    int32 (*compare)(int32, int32);
};

struct callbacks {
    int32 (*add)(int32, int32);
    int32 (*subtract)(int32, int32);
};

int32 compare(int32 left, int32 right) {
    return left - right;
}

int32 add(int32 left, int32 right) {
    return left + right;
}

int32 subtract(int32 left, int32 right) {
    return left - right;
}

static const struct callbacks table = {
    .add = &add,
    .subtract = &subtract
};

int32 caller() {
    struct callback_table* table;
    int32 (*callback)(int32, int32);
    int32 result;
    table = malloc(sizeof(struct callback_table));
    if (table == 0) {
        return 0;
    }
    table->compare = &compare;
    callback = table->compare;
    result = callback(40, 2);
    free(table);
    return result;
}

int32 through_pointer() {
    const struct callbacks *callbacks;
    int32 difference;
    callbacks = &table;
    difference = callbacks->subtract(20, 1);
    return difference;
}
```

```click
verifying "fa.c";

int32 compare(int32 left, int32 right) {
    requires 0 <= left;
    requires 0 <= right;
    requires right <= left;
    ensures result == left - right;
}

int32 add(int32 left, int32 right) {
    requires defined(left + right);
    ensures to_integer(result) == to_integer(left + right);
}

int32 subtract(int32 left, int32 right) {
    requires defined(left - right);
    ensures to_integer(result) == to_integer(left - right);
}

int32 caller() {
    ensures result == 0 or result == 38;
} by {
    step_until(statement(4).entry);
    branch {
        true => { step(); }
        false => {}
    }
    step();
    have &compare == table->compare by close();
    step_until(function.exit);
}

int32 through_pointer() {
    ensures result == 19;
} by {
    step_until(statement(3).entry);
    have callbacks->subtract == &subtract by close();
    step_until(function.exit);
}
```

```expect
pass
```

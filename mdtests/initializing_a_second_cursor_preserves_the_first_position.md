# Initializing a second cursor preserves the first cursor’s position

```c filename=cursors.c
struct input_cursor {
    int32 pos;
    int32 len;
    int32* data;
};

int32 input_cursor_init(
    struct input_cursor* owner,
    int32 data[],
    int32 length
) {
    owner->pos = 0;
    owner->len = length;
    owner->data = data;
    return 0;
}

int32 init_pair(
    struct input_cursor* left,
    struct input_cursor* right,
    int32 data[],
    int32 length
) {
    int32 ignored;
    ignored = input_cursor_init(left, data, length);
    ignored = input_cursor_init(right, data, length);
    return ignored;
}
```

```click
import click::separation;
verifying "cursors.c";

resource readable_input(data: int32*, length: int32) {
    views data[0..length];
    fact 0 <= length;
}

resource input_cursor(owner: struct input_cursor*) {
    owns *owner;
    views readable_input(owner->data, owner->len);
    fact 0 <= owner->pos;
    fact owner->pos <= owner->len;
    fact separate(
        memory(*owner),
        memory(owner->data[0..owner->len])
    );
}

int32 input_cursor_init(
    struct input_cursor* owner,
    int32 data[],
    int32 length
) {
    requires 0 <= length;
    requires separate(memory(*owner), memory(data[0..length]));
    consumes *owner;
    views readable_input(data, length) as input;

    produces input_cursor(owner) from input;
    ensures result == 0;
    ensures owner->pos == 0;
    ensures owner->len == length;
    ensures owner->data == data;
} by {
    step_until(function.exit);
    fold(input_cursor(owner));
    close();
}

int32 init_pair(
    struct input_cursor* left,
    struct input_cursor* right,
    int32 data[],
    int32 length
) {
    requires 1 <= length;
    requires separate(memory(*left), memory(data[0..length]));
    requires separate(memory(*right), memory(data[0..length]));
    consumes *left;
    consumes *right;
    views readable_input(data, length) as input;
    produces input_cursor(left) from input;
    produces input_cursor(right) from input;
    ensures left->pos == 0;
} by {
    have separate(memory(*right), memory(*left)) by close();
    step_until(statement(2).entry);
    have separate(memory(*right), memory(left->data[0..left->len])) by {
        close() using {
            left->len == length;
            left->data == data;
            separate(memory(*right), memory(data[0..length]));
        };
    }
    have left->pos == 0;
    step();
    have contains(memory(*right), statement(2).call(input_cursor_init, 0).footprint) by close();
    have contains(memory(*left), memory(left->pos)) by close();
    have separate(statement(2).call(input_cursor_init, 0).footprint, memory(left->pos)) by {
        apply(separation::separate_restrict(memory(*right), memory(*left),
            statement(2).call(input_cursor_init, 0).footprint, memory(left->pos)));
    }
    have left->pos == at(statement(2).entry, left->pos) by {
        preserve(memory(left->pos), statement(2).call(input_cursor_init, 0));
    }
}
```

```expect
pass
```

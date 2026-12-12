# Field-derived precise ownership survives metadata writes

`buffer_push` owns the whole buffer composite, writes only the old end cell,
its successor, and `owner->len`, and promises that the first cell is unchanged
when the old length is positive. The modular caller relies on that promise,
not on the callee's write footprint, to prove that `data[0]` survives the
call: a caller that only views a composite cannot see which of its cells a
callee owned.

```c filename=field_derived_buffer_push.c
struct buffer {
    int32 len;
    int32 cap;
    int32* data;
};

int32 buffer_push(struct buffer* owner, int32 value) {
    int32 index;
    index = owner->len;
    owner->data[index] = value;
    owner->len = index + 1;
    owner->data[index + 1] = 0;
    return index + 1;
}
```

```c filename=field_derived_buffer_push_preserves_first.c
struct buffer {
    int32 len;
    int32 cap;
    int32* data;
};

int32 buffer_push_preserves_first(
    struct buffer* owner,
    int32 data[],
    int32 value
) {
    int32 ignored;
    ignored = buffer_push(owner, value);
    return ignored;
}
```

```click
verifying "field_derived_buffer_push.c";
verifying "field_derived_buffer_push_preserves_first.c";

resource owned_buffer(owner: struct buffer*) {
    owns owner->len;
    owns owner->cap;
    owns owner->data;
    owns owner->data[0..owner->cap];
    fact 0 <= owner->len;
    fact owner->len < owner->cap;
    fact separate(
        memory(*owner),
        memory(owner->data[0..owner->cap])
    );
}

int32 buffer_push(struct buffer* owner, int32 value) {
    requires 1 <= owner->len;
    requires to_integer(owner->len + 1) < to_integer(owner->cap);
    owns owned_buffer(owner);

    ensures to_integer(result) == to_integer(old(owner->len) + 1);
    ensures owner->cap == old(owner->cap);
    ensures owner->data == old(owner->data);
    ensures owner->data[0] == old(owner->data[0]);
} by {
    unfold(owned_buffer(owner));
    step_until(function.exit);
    have 0 != (old(owner->len) + 1) by {
        deduce(1 <= old(owner->len));
    }
    have separate(memory(old(owner->data)[0]), memory(old(owner->data)[old(owner->len) + 1])) by {
        apply(click::separation::separate_elements(old(owner->data), 0, old(owner->len) + 1));
    }
    have at(statement(4).entry, separate(statement(4).footprint, memory(owner->data[0]))) by { close(); }
    have at(statement(4).exit, owner->data[0]) == at(statement(4).entry, owner->data[0]) by {
        preserve(at(statement(4).entry, memory(owner->data[0])), statement(4));
    }
    have separate(memory(old(owner->data)[0]), memory(old(owner->data)[old(owner->len)])) by {
        apply(click::separation::separate_elements(old(owner->data), 0, old(owner->len)));
    }
    have at(statement(2).entry, separate(statement(2).footprint, memory(owner->data[0]))) by {
        deduce(separate(memory(old(owner->data)[0]), memory(old(owner->data)[old(owner->len)])));
    }
    have at(statement(2).exit, owner->data[0]) == at(statement(2).entry, owner->data[0]) by {
        preserve(at(statement(2).entry, memory(owner->data[0])), statement(2));
    }
    have at(statement(3).entry, separate(memory(owner->len), memory(owner->data[0]))) by close();
    have at(statement(3).entry, separate(statement(3).footprint, memory(owner->data[0]))) by {
        deduce(at(statement(3).entry, separate(memory(owner->len), memory(owner->data[0]))));
    }
    have at(statement(3).exit, owner->data[0]) == at(statement(3).entry, owner->data[0]) by {
        preserve(at(statement(3).entry, memory(owner->data[0])), statement(3));
    }
    have owner->data[0] == old(owner->data[0]) by {
        rewrite(at(statement(4).exit, owner->data[0]), at(statement(4).entry, owner->data[0]));
        rewrite(at(statement(3).exit, owner->data[0]), at(statement(3).entry, owner->data[0]));
        rewrite(at(statement(2).exit, owner->data[0]), at(statement(2).entry, owner->data[0]));
        close();
    }
    have 0 <= owner->len by {
        close();
    }
    have owner->len < owner->cap by {
        deduce(
            to_integer(old(owner->len) + 1) < to_integer(old(owner->cap))
        );
    }
    fold(owned_buffer(owner));
    close();
}

int32 buffer_push_preserves_first(
    struct buffer* owner,
    int32 data[],
    int32 value
) {
    requires 1 <= owner->len;
    requires to_integer(owner->len + 1) < to_integer(owner->cap);
    requires owner->data == data;
    owns owned_buffer(owner);

    ensures data[0] == old(data[0]);
}
```

```expect
pass
```

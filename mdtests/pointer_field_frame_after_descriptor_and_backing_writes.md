# Split descriptor fields retain backing-write frame evidence

The program appends an element, increments its length, and writes the new zero
terminator through the reloaded backing pointer. Its contract owns each
descriptor field separately and keeps descriptor/backing separation explicit.
The proof states the nonnegative append index and the stored-value facts.

```c filename=owned_string_push.c
struct owned_string {
    int32 len;
    int32 cap;
    int32* data;
};

int32 owned_string_push(struct owned_string* owner, int32 value) {
    int32 index;
    index = owner->len;
    owner->data[index] = value;
    owner->len = index + 1;
    owner->data[index + 1] = 0;
    return owner->len;
}
```

```click
import click::separation;
verifying "owned_string_push.c";
predicate terminated_at(data: int32[], length: int32) {
    data[length] == 0
}

resource owned_string(owner: struct owned_string*) {
    owns owner->len;
    owns owner->cap;
    owns owner->data;
    owns owner->data[0..owner->cap];
    fact 0 <= owner->len;
    fact owner->len < owner->cap;
    fact terminated_at(owner->data, owner->len);
    fact separate(
        memory(*owner),
        memory(owner->data[0..owner->cap])
    );
}



int32 owned_string_push(struct owned_string* owner, int32 value) {
    requires to_integer(owner->len + 1) < to_integer(owner->cap);
    owns owned_string(owner);
    ensures to_integer(result) == to_integer(old(owner->len) + 1);
    ensures to_integer(owner->len) == to_integer(old(owner->len) + 1);
    ensures owner->cap == old(owner->cap);
    ensures owner->data == old(owner->data);
    ensures owner->data[old(owner->len)] == value;
    ensures owner->data[owner->len] == 0;
} by {
    unfold(owned_string(owner));
    step();
    step();
    step();
    step();
    step();
    have to_integer(owner->len) == to_integer(at(region(4).entry, (index + 1)));
    step();
    have 0 <= to_integer(old(owner->len) + 1);
    have owner->data == old(owner->data) by {
        close();
    }
    have terminated_at(owner->data, owner->len) by {
        reveal(terminated_at(owner->data, owner->len));
        close();
    }
    have at(statement(3).entry, separate(memory(owner->len), memory(owner->data[old(owner->len)]))) by close();
    have at(statement(3).entry, separate(statement(3).footprint, memory(owner->data[old(owner->len)]))) by {
        deduce(at(statement(3).entry, separate(memory(owner->len), memory(owner->data[old(owner->len)]))));
    }
    have at(statement(3).exit, owner->data[old(owner->len)]) == at(statement(3).entry, owner->data[old(owner->len)]) by {
        preserve(at(statement(3).entry, memory(owner->data[old(owner->len)])), statement(3));
    }
    have old(owner->len) != old(owner->len) + 1 by close();
    have separate(memory(old(owner->data)[old(owner->len)]), memory(old(owner->data)[old(owner->len) + 1])) by {
        apply(separation::separate_elements(old(owner->data), old(owner->len), old(owner->len) + 1));
    }
    have at(statement(4).entry, separate(statement(4).footprint, memory(owner->data[old(owner->len)]))) by close();
    have at(statement(4).exit, owner->data[old(owner->len)]) == at(statement(4).entry, owner->data[old(owner->len)]) by {
        preserve(at(statement(4).entry, memory(owner->data[old(owner->len)])), statement(4));
    }
    have owner->data[old(owner->len)] == value by {
        rewrite(at(statement(4).exit, owner->data[old(owner->len)]), at(statement(4).entry, owner->data[old(owner->len)]));
        rewrite(at(statement(3).exit, owner->data[old(owner->len)]), at(statement(3).entry, owner->data[old(owner->len)]));
        close();
    }
    have owner->data[owner->len] == 0 by {
        reveal(terminated_at(owner->data, owner->len));
        close();
    }
    fold(owned_string(owner));
    have to_integer(owner->len) == to_integer((old(owner->len) + 1)) by {
        rewrite(to_integer(owner->len), to_integer(at(region(3).entry, (index + 1))));
        close();
    }
    close();
    close();
    close();
    close();
    close();
    close();
    close();
}

```

```expect
pass
```

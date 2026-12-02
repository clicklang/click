import click::separation;

theorem incremented_zero_is_one(before: int32, after: int32) {
    requires before == 0;
    requires after == before + 1;

    ensures after == 1 by {
        rewrite(after, before + 1);
        rewrite(before, 0);
        close();
    }
}

theorem int32_equality_transitive(first: int32, second: int32, third: int32) {
    requires first == second;
    requires second == third;

    ensures first == third by {
        close();
    }
}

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

verifying "input_cursor_init.c";
verifying "input_cursor_remaining.c";
verifying "input_cursor_peek.c";
verifying "input_cursor_take.c";
verifying "input_cursor_clone.c";
verifying "input_cursor_shared_pipeline.c";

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

int32 input_cursor_remaining(struct input_cursor* owner) {
    views input_cursor(owner);

    ensures result == owner->len - owner->pos;
}

int32 input_cursor_peek(struct input_cursor* owner) {
    requires owner->pos < owner->len;
    views input_cursor(owner);

    ensures result == owner->data[owner->pos];
} by {
    observe(input_cursor(owner));
    observe(readable_input(owner->data, owner->len));
}

int32 input_cursor_take(struct input_cursor* owner) {
    requires owner->pos < owner->len;
    owns input_cursor(owner);

    ensures result == old(owner->data[owner->pos]);
    ensures owner->pos == old(owner->pos) + 1;
    ensures owner->len == old(owner->len);
    ensures owner->data == old(owner->data);
} by {
    unfold(input_cursor(owner));
    observe(readable_input(owner->data, owner->len));
    step();
    step();
    step();
    step();
    fold(input_cursor(owner));
    close();
}

int32 input_cursor_clone(
    struct input_cursor* target,
    struct input_cursor* source
) {
    requires separate(memory(*target), memory(*source));
    requires separate(
        memory(*target),
        memory(source->data[0..source->len])
    );
    consumes *target;
    views input_cursor(source) as input;

    produces input_cursor(target) from input;
    ensures result == source->pos;
    ensures target->pos == source->pos;
    ensures target->len == source->len;
    ensures target->data == source->data;
} by {
    observe(input_cursor(source));
    have contains(memory(*source), memory(source->data)) by { close(); }
    have contains(memory(*target), memory(target->pos)) by { close(); }
    have separate(memory(target->pos), memory(source->data)) by {
        apply(separation::separate_restrict(memory(*target), memory(*source),
            memory(target->pos), memory(source->data)));
    }
    have contains(memory(*target), memory(target->len)) by { close(); }
    have separate(memory(target->len), memory(source->data)) by {
        apply(separation::separate_restrict(memory(*target), memory(*source),
            memory(target->len), memory(source->data)));
    }
    have contains(memory(*target), memory(target->data)) by { close(); }
    have separate(memory(target->data), memory(source->data)) by {
        apply(separation::separate_restrict(memory(*target), memory(*source),
            memory(target->data), memory(source->data)));
    }
    have contains(memory(*source), memory(source->pos)) by { close(); }
    have separate(memory(target->pos), memory(source->pos)) by {
        apply(separation::separate_restrict(memory(*target), memory(*source),
            memory(target->pos), memory(source->pos)));
    }
    have separate(memory(target->len), memory(source->pos)) by {
        apply(separation::separate_restrict(memory(*target), memory(*source),
            memory(target->len), memory(source->pos)));
    }
    have separate(memory(target->data), memory(source->pos)) by {
        apply(separation::separate_restrict(memory(*target), memory(*source),
            memory(target->data), memory(source->pos)));
    }
    have contains(memory(*source), memory(source->len)) by { close(); }
    have separate(memory(target->pos), memory(source->len)) by {
        apply(separation::separate_restrict(memory(*target), memory(*source),
            memory(target->pos), memory(source->len)));
    }
    have separate(memory(target->len), memory(source->len)) by {
        apply(separation::separate_restrict(memory(*target), memory(*source),
            memory(target->len), memory(source->len)));
    }
    have separate(memory(target->data), memory(source->len)) by {
        apply(separation::separate_restrict(memory(*target), memory(*source),
            memory(target->data), memory(source->len)));
    }
    mark before_copy;
    step();
    have separate(statement(0).footprint, memory(source->pos)) by {
        close() using { separate(memory(target->pos), memory(source->pos)); };
    }
    have at(statement(0).exit, source->pos) == at(statement(0).entry, source->pos) by {
        preserve(memory(source->pos), statement(0));
    }
    have separate(statement(0).footprint, memory(source->len)) by {
        close() using { separate(memory(target->pos), memory(source->len)); };
    }
    have at(statement(0).exit, source->len) == at(statement(0).entry, source->len) by {
        preserve(memory(source->len), statement(0));
    }
    have separate(statement(0).footprint, memory(source->data)) by {
        close() using { separate(memory(target->pos), memory(source->data)); };
    }
    have source->data == at(before_copy, source->data) by {
        preserve(memory(source->data), statement(0));
    }
    mark after_pos;
    step();
    have separate(statement(1).footprint, memory(source->pos)) by {
        close() using { separate(memory(target->len), memory(source->pos)); };
    }
    have at(statement(1).exit, source->pos) == at(statement(1).entry, source->pos) by {
        preserve(memory(source->pos), statement(1));
    }
    have separate(statement(1).footprint, memory(source->len)) by {
        close() using { separate(memory(target->len), memory(source->len)); };
    }
    have at(statement(1).exit, source->len) == at(statement(1).entry, source->len) by {
        preserve(memory(source->len), statement(1));
    }
    have separate(statement(1).footprint, memory(source->data)) by {
        close() using { separate(memory(target->len), memory(source->data)); };
    }
    have source->data == at(before_copy, source->data) by {
        have source->data == at(after_pos, source->data) by {
            preserve(memory(source->data), statement(1));
        }
        rewrite(source->data, at(after_pos, source->data));
        close();
    }
    mark after_len;
    step();
    have separate(statement(2).footprint, memory(source->pos)) by {
        close() using { separate(memory(target->data), memory(source->pos)); };
    }
    have at(statement(2).exit, source->pos) == at(statement(2).entry, source->pos) by {
        preserve(memory(source->pos), statement(2));
    }
    have separate(statement(2).footprint, memory(source->len)) by {
        close() using { separate(memory(target->data), memory(source->len)); };
    }
    have at(statement(2).exit, source->len) == at(statement(2).entry, source->len) by {
        preserve(memory(source->len), statement(2));
    }
    have separate(statement(2).footprint, memory(source->data)) by {
        close() using { separate(memory(target->data), memory(source->data)); };
    }
    have source->data == at(before_copy, source->data) by {
        have source->data == at(after_len, source->data) by {
            preserve(memory(source->data), statement(2));
        }
        rewrite(source->data, at(after_len, source->data));
        close();
    }
    step();
    have target->data == old(source->data);
    have target->len == old(source->len);
    have separate(memory(*target), memory(target->data[0..target->len])) by {
        rewrite(target->data, old(source->data));
        rewrite(target->len, old(source->len));
        close();
    }
    fold(input_cursor(target));
    close();
}

int32 input_cursor_shared_pipeline(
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
    ensures left->pos == 1;
    ensures right->pos == 0;
    ensures result == data[0];
} by {
    have separate(memory(*right), memory(*left)) by close();
    step_until(statement(4).entry);
    have separate(input_cursor(left), memory(*right)) by close();
    have separate(memory(*right), memory(left->data[0..left->len])) by {
        close() using {
            left->len == length;
            left->data == data;
            separate(memory(*right), memory(data[0..length]));
        };
    }
    have left->pos == 0;
    have left->pos < left->len by {
        close() using {
            1 <= length;
            left->len == length;
            left->pos == 0;
        };
    }
    have left->data == data;
    step();
    have contains(memory(*right), statement(4).call(input_cursor_init, 0).footprint) by close();
    have contains(memory(*left), memory(left->pos)) by close();
    have separate(statement(4).call(input_cursor_init, 0).footprint, memory(left->pos)) by {
        apply(separation::separate_restrict(memory(*right), memory(*left),
            statement(4).call(input_cursor_init, 0).footprint, memory(left->pos)));
    }
    have left->pos == at(statement(4).entry, left->pos) by {
        preserve(memory(left->pos), statement(4).call(input_cursor_init, 0));
    }
    have contains(memory(*left), memory(left->len)) by close();
    have separate(statement(4).call(input_cursor_init, 0).footprint, memory(left->len)) by {
        apply(separation::separate_restrict(memory(*right), memory(*left),
            statement(4).call(input_cursor_init, 0).footprint, memory(left->len)));
    }
    have left->len == at(statement(4).entry, left->len) by {
        preserve(memory(left->len), statement(4).call(input_cursor_init, 0));
    }
    have contains(memory(*left), memory(left->data)) by close();
    have separate(statement(4).call(input_cursor_init, 0).footprint, memory(left->data)) by {
        apply(separation::separate_restrict(memory(*right), memory(*left),
            statement(4).call(input_cursor_init, 0).footprint, memory(left->data)));
    }
    have left->data == at(statement(4).entry, left->data) by {
        preserve(memory(left->data), statement(4).call(input_cursor_init, 0));
    }
    step();
    have left->pos < left->len by { close(); }
    have right->pos < right->len by {
        close() using {
            1 <= length;
            right->len == length;
            right->pos == 0;
        };
    }
    have right->pos == 0;
    have right->data == data;
    have left->data == data by { close(); }
    have left->len == length by { close(); }
    step();
    have contains(input_cursor(left), statement(5).call(input_cursor_take, 0).footprint) by close();
    have contains(memory(*right), memory(right->pos)) by close();
    have separate(statement(5).call(input_cursor_take, 0).footprint, memory(right->pos)) by {
        apply(separation::separate_restrict(input_cursor(left), memory(*right),
            statement(5).call(input_cursor_take, 0).footprint, memory(right->pos)));
    }
    have right->pos == at(statement(5).entry, right->pos) by {
        preserve(memory(right->pos), statement(5).call(input_cursor_take, 0));
    }
    have contains(memory(*right), memory(right->len)) by close();
    have separate(statement(5).call(input_cursor_take, 0).footprint, memory(right->len)) by {
        apply(separation::separate_restrict(input_cursor(left), memory(*right),
            statement(5).call(input_cursor_take, 0).footprint, memory(right->len)));
    }
    have right->len == at(statement(5).entry, right->len) by {
        preserve(memory(right->len), statement(5).call(input_cursor_take, 0));
    }
    have contains(memory(*right), memory(right->data)) by close();
    have separate(statement(5).call(input_cursor_take, 0).footprint, memory(right->data)) by {
        apply(separation::separate_restrict(input_cursor(left), memory(*right),
            statement(5).call(input_cursor_take, 0).footprint, memory(right->data)));
    }
    have right->data == at(statement(5).entry, right->data) by {
        preserve(memory(right->data), statement(5).call(input_cursor_take, 0));
    }
    step();
    have right->len == length by { close(); }
    have left->len == length by { close(); }
    have right->pos == 0 by { close(); }
    have 0 < right->len by {
        close() using {
            right->len == length;
            1 <= length;
        };
    }
    apply(incremented_zero_is_one(
        at(statement(5).entry, left->pos),
        left->pos
    ));
    step();
    step();
    have right_value == right->data[right->pos] by {
        close();
    }
    have right->pos == 0;
    have right->data == data;
    have right_value == right->data[right->pos];
    have right->data[right->pos] == data[0] by {
        close() using {
            right->pos == 0;
            right->data == data;
        };
    }
    apply(int32_equality_transitive(right_value, right->data[right->pos], data[0]));
    step();
    close();
}

import click::integer;
verifying "cJSON.c";

theorem whitespace_last_byte(k: uint64, start: uint64) {
    requires to_integer(start) <= to_integer(k);
    requires to_integer(k) < to_integer(start) + 1;
    ensures k == start by {
        have to_integer(k) <= to_integer(start) by deduce(to_integer(k) < to_integer(start) + 1);
        close();
    }
}

parse_buffer *buffer_skip_whitespace(parse_buffer * const buffer) {
    owns buffer->offset;
    views buffer->content;
    views buffer->length;
    let content = buffer->content;
    let length = buffer->length;
    requires buffer != 0;
    requires content != 0;
    views content[0..length];
    ensures result == buffer;
    ensures old(buffer->offset) < length implies
        old(buffer->offset) <= buffer->offset and buffer->offset < length;
    ensures old(buffer->offset) >= length implies buffer->offset == old(buffer->offset);
    ensures forall (k: uint64) {
        old(buffer->offset) <= k and k < buffer->offset implies content[k] <= 32
    };
    ensures old(buffer->offset) < length implies
        content[buffer->offset] > 32 or buffer->offset + 1 == length;
} by {
    step();
    step();
    if buffer->offset >= buffer->length {
        step_until(function.exit);
    } else {
        step_until(loop(0).entry);
        have separate(memory(buffer->offset),
            memory(buffer->content[0u64..buffer->length]) * memory({buffer->content, buffer->length})) by { close(); }
        loop {
            decreases buffer->length - buffer->offset;
            invariant old(buffer->offset) <= buffer->offset and buffer->offset <= buffer->length;
            invariant forall (k: uint64) {
                old(buffer->offset) <= k and k < buffer->offset implies buffer->content[k] <= 32
            };
            otherwise {
                have buffer->offset >= buffer->length or buffer->content[buffer->offset] > 32 by { close(); }
            }
            maintain by {
                have buffer->content[buffer->offset] <= 32 by { close(); }
                step();
                have forall (k: uint64) {
                    old(buffer->offset) <= k and k < buffer->offset implies buffer->content[k] <= 32
                } by {
                    intro() { intro() {
                    have at(statement(2).statement(0).entry, buffer->offset) + 1 == buffer->offset by { close(); }
                    if k < at(statement(2).statement(0).entry, buffer->offset) {
                        have at(statement(2).statement(0).entry, buffer->content[k]) <= 32 by {
                            instantiate(forall (k1: uint64) {
                                old(buffer->offset) <= k1 and k1 < at(statement(2).statement(0).entry, buffer->offset)
                                    implies at(statement(2).statement(0).entry, buffer->content[k1]) <= 32
                            }, k);
                            close();
                        }
                        have k < old(buffer->length) by { close(); }
                        have separate(memory((&buffer->offset)[0..1]), memory((buffer->content + k)[0..1])) by { close(); }
                        have separate(statement(2).statement(0).footprint, memory((buffer->content + k)[0..1])) by { close(); }
                        have buffer->content[k] == at(statement(2).statement(0).entry, buffer->content[k]) by {
                            close();
                        }
                        close();
                    } else {
                        have to_integer(at(statement(2).statement(0).entry, buffer->offset)) <= to_integer(k) by close();
                        have to_integer(k) < to_integer(buffer->offset) by close();
                        have to_integer(at(statement(2).statement(0).entry, buffer->offset)) + 1 == to_integer(buffer->offset) by close();
                        have to_integer(k) < to_integer(at(statement(2).statement(0).entry, buffer->offset)) + 1 by {
                            rewrite(to_integer(at(statement(2).statement(0).entry, buffer->offset)) + 1, to_integer(buffer->offset));
                            close();
                        }
                        apply(whitespace_last_byte(k, at(statement(2).statement(0).entry, buffer->offset)));
                        have k < old(buffer->length) by close();
                        have separate(memory((&buffer->offset)[0..1]), memory((buffer->content + k)[0..1])) by close();
                        have separate(statement(2).statement(0).footprint, memory((buffer->content + k)[0..1])) by close();
                        have buffer->content[k] == at(statement(2).statement(0).entry, buffer->content[k]) by close();
                        rewrite(buffer->content[k], at(statement(2).statement(0).entry, buffer->content[k]));
                        rewrite(k, at(statement(2).statement(0).entry, buffer->offset));
                        close();
                    }
                    } }
                }
            }
        }
        have separate(memory((&buffer->offset as (uint8 *))[0..8]), memory(buffer->content) * memory(buffer->length) * memory(buffer->content[0..buffer->length])) by { close(); }
        if buffer->offset == buffer->length {
            step();
            have at(statement(3).statement(0).entry, buffer->offset) == at(loop(0).exit, buffer->offset) by { close(); }
            have 1 <= buffer->offset by { close(); }
            step();
            have buffer->offset == (at(statement(3).statement(0).entry, buffer->offset) - 1u64) as uint64 by { close(); }
            apply(integer::uint64_subtract_to_integer(at(statement(3).statement(0).entry, buffer->offset), 1u64));
            have to_integer(buffer->offset) + 1 == to_integer(at(loop(0).exit, buffer->offset)) by { close(); }
            step_until(function.exit);
            have to_integer(buffer->offset) + 1 == to_integer(old(buffer->length)) by { close(); }
            have old(buffer->offset) <= buffer->offset by { close(); }
            have buffer->offset < old(buffer->length) by { close(); }
            have forall (k: uint64) {
                old(buffer->offset) <= k and k < buffer->offset implies buffer->content[k] <= 32
            } by {
                intro() { intro() {
                    have k < at(loop(0).exit, buffer->offset) by { close(); }
                    have at(loop(0).exit, buffer->content[k]) <= 32 by {
                        instantiate(forall (k1: uint64) {
                            old(buffer->offset) <= k1 and k1 < at(loop(0).exit, buffer->offset)
                                implies at(loop(0).exit, buffer->content[k1]) <= 32
                        }, k);
                        close();
                    }
                    have at(statement(3).statement(0).entry, buffer->content[k]) == at(loop(0).exit, buffer->content[k]) by { close(); }
                    have k < old(buffer->length) by { close(); }
                    have separate(memory((&buffer->offset)[0..1]), memory((buffer->content + k)[0..1])) by { close(); }
                    have separate(statement(3).statement(0).footprint, memory((buffer->content + k)[0..1])) by { close(); }
                    have at(statement(3).statement(0).exit, buffer->content[k]) == at(statement(3).statement(0).entry, buffer->content[k]) by {
                        close();
                    }
                    have buffer->content[k] == at(statement(3).statement(0).exit, buffer->content[k]) by { close(); }
                    close();
                } }
            }
        } else {
            have at(loop(0).exit, buffer->offset) < old(buffer->length) by { close(); }
            have at(loop(0).exit, buffer->offset >= buffer->length or buffer->content[buffer->offset] > 32) by { close(); }
            have at(loop(0).exit, buffer->content[buffer->offset]) > 32 by { close(); }
            step_until(function.exit);
        }
    }
}

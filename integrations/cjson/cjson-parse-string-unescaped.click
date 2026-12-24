verifying "cJSON.c";
import "cjson-utf16-literal-to-utf8.click";
import click::integer;
import click::separation;

// If the span wrapped, a readable byte in it would have address zero.
theorem byte_span_bound(p: uint8*, n: uint64) {
    requires viewable(memory(p[0u64..n]));
    requires 0u64 < n;
    ensures to_integer(address(p)) + to_integer(n) <= 18446744073709551615 by {
        if 0u64 < address(p) {
            have 0u64 < address(p) by { close(); }
            apply(integer::uint64_subtract_to_integer(18446744073709551615u64, address(p)));
            have to_integer((18446744073709551615u64 - address(p))) + 1 <= 18446744073709551615 by { close(); }
            apply(integer::uint64_add_to_integer((18446744073709551615u64 - address(p)), 1u64));
            if ((18446744073709551615u64 - address(p)) + 1u64) <= n {
                apply(separation::viewable_offset_nonnull(p, 0u64, n, ((18446744073709551615u64 - address(p)) + 1u64)));
                apply(integer::uint8_pointer_add_address_uint64(p, ((18446744073709551615u64 - address(p)) + 1u64)));
                have ((address(p) + ((18446744073709551615u64 - address(p)) + 1u64) * 1u64) as uint64) == 0u64 by { close(); }
                have address(p + ((18446744073709551615u64 - address(p)) + 1u64)) == 0u64 by { close(); }
                close();
            } else { close(); }
        } else { close(); }
    }
}

theorem byte_offset_address(p: uint8*, k: uint64) {
    requires to_integer(address(p)) + to_integer(k) <= 18446744073709551615;
    ensures to_integer(address(p + k)) == to_integer(address(p)) + to_integer(k) by {
        apply(integer::uint8_pointer_add_address_uint64(p, k));
        have ((address(p) + k * 1u64) as uint64) == address(p) + k by { close(); }
        apply(integer::uint64_add_to_integer(address(p), k));
        have address(p + k) == address(p) + k by { close(); }
        close();
    }
}

theorem byte_cursor_exit(p: uint8*, i: uint64, stop: uint64, n: uint64) {
    requires viewable(memory(p[0u64..n]));
    requires i <= stop;
    requires stop < n;
    requires address(p + stop) <= address(p + i);
    ensures i == stop by {
        have 0u64 < n by { close(); }
        apply(byte_span_bound(p, n));
        have to_integer(address(p)) + to_integer(i) <= 18446744073709551615 by { close(); }
        have to_integer(address(p)) + to_integer(stop) <= 18446744073709551615 by { close(); }
        apply(byte_offset_address(p, i));
        apply(byte_offset_address(p, stop));
        have to_integer(address(p + stop)) <= to_integer(address(p + i)) by { close(); }
        have to_integer(stop) <= to_integer(i) by { close(); }
        have to_integer(i) == to_integer(stop) by { close(); }
        close();
    }
}

// The write at input index x cannot change an earlier output byte j.
theorem separate_copied_byte(p: uint8*, x: uint64, o: uint64, j: uint64) {
    requires to_integer(o) + 1 <= to_integer(x);
    requires j < x - (o + 1u64);
    ensures separate(memory(p[x - (o + 1u64)]), memory(p[j])) by {
        have to_integer(o) + 1 <= 18446744073709551615 by { close(); }
        apply(integer::uint64_add_to_integer(o, 1u64));
        have to_integer(o + 1u64) <= to_integer(x) by { close(); }
        apply(integer::uint64_subtract_to_integer(x, o + 1u64));
        have to_integer(j) < to_integer(x - (o + 1u64)) by { close(); }
        have j < ((x - (o + 1u64)) as uint64) by { close(); }
        have ((x - (o + 1u64)) as uint64) != j by { close(); }
        apply(separation::separate_elements(p, x - (o + 1u64), j));
        close();
    }
}

contract void* Allocate(uint64 size) {
    requires 0u64 < size and size <= 2147483647u64;
    if result != 0 {
        allocates(result, size);
        produces uninitialized((result as (uint8 *))[0u64..size]);
    }
}

cJSON_bool parse_string(cJSON * const item, parse_buffer * const input_buffer) {
    let start: uint64;
    owns item->type;
    owns item->valuestring;
    owns input_buffer->offset;
    views input_buffer->content;
    views input_buffer->length;
    views input_buffer->hooks.allocate;
    requires Allocate(input_buffer->hooks.allocate);
    let content = input_buffer->content;
    let length = input_buffer->length;
    let offset = input_buffer->offset;
    requires start == input_buffer->offset;
    requires offset + 1 < length;
    views content[0..length];
    requires content[offset] == 34;
    requires length < 2147483647u64;
    requires exists (stop: uint64) {
        input_buffer->offset < stop and stop < input_buffer->length and
        input_buffer->content[stop] == 34 and
        forall (k: uint64) {
            input_buffer->offset < k and k < stop implies
            input_buffer->content[k] != 34 and input_buffer->content[k] != 92
        }
    };
    if result != 0 {
        produces allocation(item->valuestring, input_buffer->offset - start);
    }
    ensures result == 1 implies exists (end: uint64) {
        input_buffer->offset == end + 1u64 and
        old(input_buffer->offset) < end and end < old(input_buffer->length) and
        old(input_buffer->content[end]) == 34 and
        forall (k: uint64) {
            old(input_buffer->offset) < k and k < end implies
            old(input_buffer->content[k]) != 34 and old(input_buffer->content[k]) != 92
        }
    };
    ensures result == 1 implies forall (j: uint64) {
        j < ((input_buffer->offset - start) - 2u64) implies
        (item->valuestring as (uint8 *))[j] == old(input_buffer->content[(input_buffer->offset + 1u64) + j])
    };
    ensures result == 0 or result == 1;
    ensures result == 0 implies input_buffer->offset == old(input_buffer->offset) + 1u64;
    ensures result == 0 implies item->type == old(item->type);
    ensures result == 0 implies item->valuestring == old(item->valuestring);
    ensures result == 1 implies item->type == 16;
    ensures result == 1 implies input_buffer->offset > old(input_buffer->offset) + 1;
    ensures result == 1 implies (item->valuestring as (uint8 *))[(input_buffer->offset - start) - 2u64] == 0u8;
} by {
    let stop = obtain(exists (stop: uint64) {
        input_buffer->offset < stop and stop < input_buffer->length and
        input_buffer->content[stop] == 34 and
        forall (k: uint64) {
            input_buffer->offset < k and k < stop implies
            input_buffer->content[k] != 34 and input_buffer->content[k] != 92
        }
    });
    have input_buffer->offset < input_buffer->length by { close(); }
    have to_integer(input_buffer->offset) + to_integer(1u64) <= 18446744073709551615 by { close(); }
    apply(integer::uint64_add_to_integer(input_buffer->offset, 1u64));
    have to_integer(input_buffer->offset + 1u64) < to_integer(input_buffer->length) by { close(); }
    have input_buffer->offset + 1u64 < input_buffer->length by { close(); }
    apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, input_buffer->offset, 1u64));
    step_until(loop(0).entry);
    have program::input_end == input_buffer->content + (input_buffer->offset + 1u64) by { close(); }
    apply(integer::uint8_pointer_add_address_uint64(input_buffer->content, input_buffer->offset + 1u64));
    have address(program::input_end) == ((address(input_buffer->content) + (input_buffer->offset + 1u64) * 1u64) as uint64) by { close(); }
    have 0u64 < input_buffer->length by { close(); }
    have 0u64 <= input_buffer->length by { close(); }
    have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, 0u64));
    have input_buffer->content != 0 by { close(); }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, input_buffer->offset + 1u64));
    have program::input_end != 0 by { close(); }
    have same_allocation(input_buffer->content, program::input_end) by { close(); }
    have to_integer(input_buffer->offset) + 1 <= 9223372036854775807 by { close(); }
    apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content, program::input_end, input_buffer->offset + 1u64));
    have (program::input_end - input_buffer->content) as uint64 < input_buffer->length by { close(); }
    have (program::input_end - input_buffer->content) as uint64 == input_buffer->offset + 1u64 by { close(); }
    have program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64) by {
        rewrite((program::input_end - input_buffer->content) as uint64, input_buffer->offset + 1u64);
        close();
    }
    loop {
        decreases to_integer(stop) - to_integer(program::input_end - input_buffer->content);
        invariant program::skipped_bytes == 0u64;
        invariant same_allocation(program::input_end, input_buffer->content);
        invariant to_integer(input_buffer->offset) < to_integer(program::input_end - input_buffer->content);
        invariant to_integer(program::input_end - input_buffer->content) <= to_integer(stop);
        invariant program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64);
        otherwise {
            have (program::input_end - input_buffer->content) as uint64 <= stop by { close(); }
            have stop < input_buffer->length by { close(); }
            have (program::input_end - input_buffer->content) as uint64 < input_buffer->length by { close(); }
            have program::input_end[0] == 34 by { close(); }
        }
        maintain by {
            have input_buffer->offset < ((program::input_end - input_buffer->content) as uint64) by { close(); }
            have ((program::input_end - input_buffer->content) as uint64) <= stop by { close(); }
            have program::input_end[0] != 34 by { close(); }
            have input_buffer->content[((program::input_end - input_buffer->content) as uint64)] != 34 by {
                rewrite(input_buffer->content + ((program::input_end - input_buffer->content) as uint64), program::input_end);
                close();
            }
            have input_buffer->content[stop] == 34 by { close(); }
            have ((program::input_end - input_buffer->content) as uint64) != stop by {
            if ((program::input_end - input_buffer->content) as uint64) == stop {
                have input_buffer->content[((program::input_end - input_buffer->content) as uint64)] == 34 by {
                    rewrite(((program::input_end - input_buffer->content) as uint64), stop);
                    close();
                }
                close();
            } else { close(); }
            }
            have ((program::input_end - input_buffer->content) as uint64) < stop by { close(); }
            instantiate(forall (k: uint64) {
                input_buffer->offset < k and k < stop implies
                input_buffer->content[k] != 34 and input_buffer->content[k] != 92
            }, ((program::input_end - input_buffer->content) as uint64));
            have input_buffer->content[((program::input_end - input_buffer->content) as uint64)] != 92 by { close(); }
            have program::input_end[0] != 92 by {
                rewrite(program::input_end, input_buffer->content + ((program::input_end - input_buffer->content) as uint64));
                close();
            }
            step();
            step();
            step();
            have program::input_end == at(loop(0).head, program::input_end) + 1u64 by { close(); }
            have to_integer(((at(loop(0).head, program::input_end) - input_buffer->content) as uint64)) + 1 <= 18446744073709551615 by { close(); }
            apply(integer::uint64_add_to_integer(((at(loop(0).head, program::input_end) - input_buffer->content) as uint64), 1u64));
            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, ((at(loop(0).head, program::input_end) - input_buffer->content) as uint64), 1u64));
            have program::input_end == input_buffer->content + (((at(loop(0).head, program::input_end) - input_buffer->content) as uint64) + 1u64) by { close(); }
            have same_allocation(input_buffer->content, program::input_end) by { close(); }
            have ((at(loop(0).head, program::input_end) - input_buffer->content) as uint64) + 1u64 <= input_buffer->length by { close(); }
            have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
            apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, ((at(loop(0).head, program::input_end) - input_buffer->content) as uint64) + 1u64));
            have program::input_end != 0 by { close(); }
            apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content, program::input_end, ((at(loop(0).head, program::input_end) - input_buffer->content) as uint64) + 1u64));
            have (program::input_end - input_buffer->content) as uint64 == ((at(loop(0).head, program::input_end) - input_buffer->content) as uint64) + 1u64 by { close(); }
            have program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64) by {
                rewrite((program::input_end - input_buffer->content) as uint64, ((at(loop(0).head, program::input_end) - input_buffer->content) as uint64) + 1u64);
                close();
            }
        }
    }
    have (program::input_end - input_buffer->content) as uint64 < input_buffer->length by { close(); }
    have program::input_end[0] == 34 by { close(); }
    have input_buffer->offset < ((program::input_end - input_buffer->content) as uint64) by { close(); }
    have ((program::input_end - input_buffer->content) as uint64) <= stop by { close(); }
    have ((program::input_end - input_buffer->content) as uint64) == stop by {
        if ((program::input_end - input_buffer->content) as uint64) < stop {
            instantiate(forall (k: uint64) {
                input_buffer->offset < k and k < stop implies
                input_buffer->content[k] != 34 and input_buffer->content[k] != 92
            }, ((program::input_end - input_buffer->content) as uint64));
            have input_buffer->content[((program::input_end - input_buffer->content) as uint64)] != 34 by { close(); }
            have program::input_end[0] != 34 by {
                rewrite(program::input_end, input_buffer->content + ((program::input_end - input_buffer->content) as uint64));
                close();
            }
            close();
        } else { close(); }
    }
    have program::input_end == input_buffer->content + stop by {
        rewrite(stop, ((program::input_end - input_buffer->content) as uint64));
        close();
    }
    step();
    step();
    step();
    have input_buffer->offset < stop by { close(); }
    apply(integer::uint64_subtract_to_integer(stop, input_buffer->offset));
    apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, input_buffer->offset, stop - input_buffer->offset));
    have input_buffer->offset + (stop - input_buffer->offset) == stop by { close(); }
    apply(integer::uint64_add_to_integer(input_buffer->offset, stop - input_buffer->offset));
    have to_integer(input_buffer->offset + (stop - input_buffer->offset)) == to_integer(stop) by { close(); }
    have program::input_end == input_buffer->content + (input_buffer->offset + (stop - input_buffer->offset)) by { close(); }
    have program::input_end == (input_buffer->content + input_buffer->offset) + (stop - input_buffer->offset) by { close(); }
    have program::input_end != 0 by { close(); }
    have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, input_buffer->offset));
    have same_allocation(input_buffer->content + input_buffer->offset, program::input_end) by { close(); }
    apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content + input_buffer->offset, program::input_end, stop - input_buffer->offset));
    have (program::input_end - (input_buffer->content + input_buffer->offset)) as uint64 == stop - input_buffer->offset by { close(); }
    have program::allocation_length == stop - input_buffer->offset by { close(); }
    have to_integer(program::allocation_length) + 1 <= 2147483647 by { close(); }
    apply(integer::uint64_add_to_integer(program::allocation_length, 1u64));
    have 0u64 < program::allocation_length + 1u64 by { close(); }
    have program::allocation_length + 1u64 <= 2147483647u64 by { close(); }
    step();
    step();
    branch {
        true => {
            have program::input_pointer != 0 by { close(); }
            have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
            step_until(function.exit);
        }
        false => {
        }
    }
    step_until(loop(1).entry);
    have program::input_pointer == input_buffer->content + (input_buffer->offset + 1u64) by { close(); }
    have program::output_pointer == program::output by { close(); }
    have separate(memory(item->type), ((memory(input_buffer->hooks.allocate) * memory(input_buffer->content[0u64..input_buffer->length])) * memory({input_buffer->content, input_buffer->length}))) by { close(); }
    have separate(memory(item->valuestring), ((memory(input_buffer->hooks.allocate) * memory(input_buffer->content[0u64..input_buffer->length])) * memory({input_buffer->content, input_buffer->length}))) by { close(); }
    have separate(memory(input_buffer->offset), ((memory(input_buffer->hooks.allocate) * memory(input_buffer->content[0u64..input_buffer->length])) * memory({input_buffer->content, input_buffer->length}))) by { close(); }
    have separate(memory(output[0u64..allocation_length + 1u64]), ((memory(input_buffer->hooks.allocate) * memory(input_buffer->content[0u64..input_buffer->length])) * memory({input_buffer->content, input_buffer->length}))) by { close(); }
    have forall (k: uint64) {
        old(input_buffer->offset) < k and k < stop implies
        input_buffer->content[k] != 34 and input_buffer->content[k] != 92 and input_buffer->content[k] == old(input_buffer->content[k])
    } by {
        intro() {
            intro() {
                have k < input_buffer->length by { close(); }
                have contains(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_buffer->content[k])) by {
                    apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                }
                instantiate(at(function.entry, forall (k: uint64) {
                    input_buffer->offset < k and k < stop implies
                    input_buffer->content[k] != 34 and input_buffer->content[k] != 92
                }), k);
                have old(input_buffer->content[k]) != 34 and old(input_buffer->content[k]) != 92 by { close(); }
                have input_buffer->content[k] == old(input_buffer->content[k]) by { close(); }
                close();
            }
        }
    }
    loop {
        decreases to_integer(stop) - to_integer(program::input_pointer - input_buffer->content);
        owns output[0u64..allocation_length + 1u64];
        invariant same_allocation(program::input_pointer, input_buffer->content);
        invariant input_buffer->offset == old(input_buffer->offset);
        invariant same_allocation(program::input_pointer, program::input_end);
        invariant to_integer(input_buffer->offset) < to_integer(program::input_pointer - input_buffer->content);
        invariant to_integer(program::input_pointer - input_buffer->content) <= to_integer(stop);
        invariant program::input_pointer == input_buffer->content + ((program::input_pointer - input_buffer->content) as uint64);
        invariant program::output_pointer == program::output + (((program::input_pointer - input_buffer->content) as uint64) - (input_buffer->offset + 1u64));
        invariant forall (j: uint64) {
            j < (((program::input_pointer - input_buffer->content) as uint64) - (old(input_buffer->offset) + 1u64)) implies
            program::output[j] == old(input_buffer->content[(input_buffer->offset + 1u64) + j])
        };
        invariant forall (k: uint64) {
            old(input_buffer->offset) < k and k < stop implies
            input_buffer->content[k] != 34 and input_buffer->content[k] != 92 and input_buffer->content[k] == old(input_buffer->content[k])
        };
        maintain by {
            have ((program::input_pointer - input_buffer->content) as uint64) <= stop by { close(); }
            have stop < input_buffer->length by { close(); }
            have ((program::input_pointer - input_buffer->content) as uint64) < input_buffer->length by { close(); }
            have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
            have input_buffer->offset < ((program::input_pointer - input_buffer->content) as uint64) by { close(); }
            have program::input_end == input_buffer->content + stop by { close(); }
            have (program::input_pointer as uint64) < (program::input_end as uint64) by { close(); }
            have ((program::input_pointer - input_buffer->content) as uint64) < stop by {
                if ((program::input_pointer - input_buffer->content) as uint64) == stop {
                    have program::input_pointer == program::input_end by {
                        rewrite(program::input_end, input_buffer->content + stop);
                        rewrite(stop, (program::input_pointer - input_buffer->content) as uint64);
                        close();
                    }
                    have not ((program::input_pointer as uint64) < (program::input_end as uint64)) by {
                        rewrite(program::input_pointer, program::input_end);
                        close();
                    }
                    close();
                } else { close(); }
            }
            have old(input_buffer->offset) < ((program::input_pointer - input_buffer->content) as uint64) by { close(); }
            instantiate(forall (k: uint64) {
                old(input_buffer->offset) < k and k < stop implies
                input_buffer->content[k] != 34 and input_buffer->content[k] != 92 and input_buffer->content[k] == old(input_buffer->content[k])
            }, ((program::input_pointer - input_buffer->content) as uint64));
            have input_buffer->content[((program::input_pointer - input_buffer->content) as uint64)] != 92 by { close(); }
            have program::input_pointer[0] != 92 by {
                rewrite(program::input_pointer, input_buffer->content + ((program::input_pointer - input_buffer->content) as uint64));
                close();
            }
            step();
            have program::allocation_length == stop - input_buffer->offset by { close(); }
            have ((((program::input_pointer - input_buffer->content) as uint64) - (input_buffer->offset + 1u64)) as uint64) < ((program::allocation_length + 1u64) as uint64) by { close(); }
            step() { requires separate(memory(output_pointer[0]), memory(output_pointer)) by close(); }
            have separate(memory(input_buffer->content[0u64..input_buffer->length]), memory(output_pointer)) by { close(); }
            have contains(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_buffer->content[((program::input_pointer - input_buffer->content) as uint64)])) by {
                apply(click::separation::contains_element(input_buffer->content, 0u64, input_buffer->length, ((program::input_pointer - input_buffer->content) as uint64)));
            }
            have contains(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_pointer[0])) by {
                rewrite(program::input_pointer, input_buffer->content + ((program::input_pointer - input_buffer->content) as uint64));
                close();
            }
            have contains(memory(output_pointer), memory(output_pointer)) by { apply(click::separation::contains_refl(memory(output_pointer))); }
            step() { requires separate(memory(input_pointer[0]), memory(output_pointer)) by {
                apply(click::separation::separate_restrict(memory(input_buffer->content[0u64..input_buffer->length]), memory(output_pointer), memory(input_pointer[0]), memory(output_pointer)));
            } }
            step() { requires separate(memory(output_pointer[0]), memory(input_pointer)) by close(); }
            have separate(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_pointer)) by { close(); }
            have contains(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_pointer[0])) by {
                rewrite(program::input_pointer, input_buffer->content + ((program::input_pointer - input_buffer->content) as uint64));
                close();
            }
            have contains(memory(input_pointer), memory(input_pointer)) by { apply(click::separation::contains_refl(memory(input_pointer))); }
            step() { requires separate(memory(input_pointer[0]), memory(input_pointer)) by {
                apply(click::separation::separate_restrict(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_pointer), memory(input_pointer[0]), memory(input_pointer)));
            } }
            step(); step();
            step();
            have program::input_pointer == at(loop(1).head, program::input_pointer) + 1u64 by { close(); }
            have to_integer(((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64)) + 1 <= 18446744073709551615 by { close(); }
            apply(integer::uint64_add_to_integer(((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64), 1u64));
            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, ((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64), 1u64));
            have program::input_pointer == input_buffer->content + (((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64) + 1u64) by { close(); }
            have same_allocation(input_buffer->content, program::input_pointer) by { close(); }
            have ((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64) + 1u64 <= input_buffer->length by { close(); }
            have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
            apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, ((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64) + 1u64));
            have program::input_pointer != 0 by { close(); }
            apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content, program::input_pointer, ((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64) + 1u64));
            have (program::input_pointer - input_buffer->content) as uint64 == ((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64) + 1u64 by { close(); }
            have program::input_pointer == input_buffer->content + ((program::input_pointer - input_buffer->content) as uint64) by {
                rewrite((program::input_pointer - input_buffer->content) as uint64, ((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64) + 1u64);
                close();
            }
            have to_integer(input_buffer->offset) < to_integer(program::input_pointer - input_buffer->content) by { close(); }
            have to_integer(program::input_pointer - input_buffer->content) <= to_integer(stop) by { close(); }
            have program::output_pointer == at(loop(1).head, program::output_pointer) + 1u64 by { close(); }
            have to_integer((((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64) - (input_buffer->offset + 1u64))) + 1 <= 18446744073709551615 by { close(); }
            apply(integer::uint8_pointer_add_associate_uint64(program::output, (((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64) - (input_buffer->offset + 1u64)), 1u64));
            have program::output_pointer == program::output + ((((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64) - (input_buffer->offset + 1u64)) + 1u64) by { close(); }
            have (((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64) - (input_buffer->offset + 1u64)) + 1u64 == (((program::input_pointer - input_buffer->content) as uint64) - (input_buffer->offset + 1u64)) by { close(); }
            have program::output_pointer == program::output + (((program::input_pointer - input_buffer->content) as uint64) - (input_buffer->offset + 1u64)) by { close(); }
            have forall (k: uint64) {
                old(input_buffer->offset) < k and k < stop implies
                input_buffer->content[k] != 34 and input_buffer->content[k] != 92 and input_buffer->content[k] == old(input_buffer->content[k])
            } by {
                intro() {
                    intro() {
                        instantiate(at(loop(1).head, forall (k: uint64) {
                            old(input_buffer->offset) < k and k < stop implies
                            input_buffer->content[k] != 34 and input_buffer->content[k] != 92 and input_buffer->content[k] == old(input_buffer->content[k])
                        }), k);
                        have k < input_buffer->length by { close(); }
                        have contains(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_buffer->content[k])) by {
                            apply(click::separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                        }
                        have separate(memory(output_pointer), memory(input_buffer->content[0u64..input_buffer->length])) by { close(); }
                        have contains(memory(output_pointer), memory(output_pointer)) by { apply(separation::contains_refl(memory(output_pointer))); }
                        have separate(memory(output_pointer), memory(input_buffer->content[k])) by {
                            apply(separation::separate_restrict(memory(output_pointer), memory(input_buffer->content[0u64..input_buffer->length]), memory(output_pointer), memory(input_buffer->content[k])));
                        }
                        have separate(statement(7).statement(0).statement(0).region(4).footprint, memory(input_buffer->content[k])) by { close(); }
                        have at(statement(7).statement(0).statement(0).region(4).exit, input_buffer->content[k]) == at(statement(7).statement(0).statement(0).region(4).entry, input_buffer->content[k]) by { close(); }
                        have separate(memory(input_pointer), memory(input_buffer->content[0u64..input_buffer->length])) by { close(); }
                        have contains(memory(input_pointer), memory(input_pointer)) by { apply(separation::contains_refl(memory(input_pointer))); }
                        have separate(memory(input_pointer), memory(input_buffer->content[k])) by {
                            apply(separation::separate_restrict(memory(input_pointer), memory(input_buffer->content[0u64..input_buffer->length]), memory(input_pointer), memory(input_buffer->content[k])));
                        }
                        have separate(statement(7).statement(0).statement(0).region(5).footprint, memory(input_buffer->content[k])) by { close(); }
                        have at(statement(7).statement(0).statement(0).region(5).exit, input_buffer->content[k]) == at(statement(7).statement(0).statement(0).region(5).entry, input_buffer->content[k]) by { close(); }
                        have separate(at(statement(7).statement(0).statement(0).region(4).entry, memory(output_pointer[0])), memory(input_buffer->content[0u64..input_buffer->length])) by { close(); }
                        have contains(at(statement(7).statement(0).statement(0).region(4).entry, memory(output_pointer[0])), at(statement(7).statement(0).statement(0).region(4).entry, memory(output_pointer[0]))) by { apply(separation::contains_refl(at(statement(7).statement(0).statement(0).region(4).entry, memory(output_pointer[0])))); }
                        have separate(at(statement(7).statement(0).statement(0).region(4).entry, memory(output_pointer[0])), memory(input_buffer->content[k])) by {
                            apply(separation::separate_restrict(at(statement(7).statement(0).statement(0).region(4).entry, memory(output_pointer[0])), memory(input_buffer->content[0u64..input_buffer->length]), at(statement(7).statement(0).statement(0).region(4).entry, memory(output_pointer[0])), memory(input_buffer->content[k])));
                        }
                        have separate(statement(7).statement(0).statement(0).region(6).footprint, memory(input_buffer->content[k])) by { close(); }
                        have at(statement(7).statement(0).statement(0).region(6).exit, input_buffer->content[k]) == at(statement(7).statement(0).statement(0).region(6).entry, input_buffer->content[k]) by { close(); }
                        have input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) by { close(); }
                        close();
                    }
                }
            }
            // Preserve the earlier prefix and account for the byte just copied.
            have forall (j: uint64) {
                j < (((program::input_pointer - input_buffer->content) as uint64) - (old(input_buffer->offset) + 1u64)) implies
                program::output[j] == old(input_buffer->content[(input_buffer->offset + 1u64) + j])
            } by {
                intro() {
                    intro() {
                        if j < (((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64) - (old(input_buffer->offset) + 1u64)) {
                            instantiate(at(loop(1).head, forall (j: uint64) {
                                j < (((program::input_pointer - input_buffer->content) as uint64) - (old(input_buffer->offset) + 1u64)) implies
                                program::output[j] == old(input_buffer->content[(input_buffer->offset + 1u64) + j])
                            }), j);
                            have at(loop(1).head, program::output[j]) == old(input_buffer->content[(input_buffer->offset + 1u64) + j]) by { close(); }
                            have separate(memory(output_pointer), memory(output[j])) by { close(); }
                            have separate(statement(7).statement(0).statement(0).region(4).footprint, memory(output[j])) by { close(); }
                            have at(statement(7).statement(0).statement(0).region(4).exit, program::output[j]) == at(statement(7).statement(0).statement(0).region(4).entry, program::output[j]) by { close(); }
                            have separate(memory(input_pointer), memory(output[j])) by { close(); }
                            have separate(statement(7).statement(0).statement(0).region(5).footprint, memory(output[j])) by { close(); }
                            have at(statement(7).statement(0).statement(0).region(5).exit, program::output[j]) == at(statement(7).statement(0).statement(0).region(5).entry, program::output[j]) by { close(); }
                            have to_integer(old(input_buffer->offset)) + 1 <= to_integer(((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64)) by { close(); }
                            apply(separate_copied_byte(program::output, ((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64), old(input_buffer->offset), j));
                            have at(loop(1).head, program::output_pointer) == program::output + (((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64) - (old(input_buffer->offset) + 1u64)) by { close(); }
                            have separate(at(statement(7).statement(0).statement(0).region(4).entry, memory(output_pointer[0])), memory(output[j])) by { close(); }
                            have separate(statement(7).statement(0).statement(0).region(6).footprint, memory(output[j])) by { close(); }
                            have at(statement(7).statement(0).statement(0).region(6).exit, program::output[j]) == at(statement(7).statement(0).statement(0).region(6).entry, program::output[j]) by { close(); }
                            have program::output[j] == at(loop(1).head, program::output[j]) by { close(); }
                            close();
                        } else {
                            have j == (((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64) - (old(input_buffer->offset) + 1u64)) by { close(); }
                            have program::output + j == at(loop(1).head, program::output_pointer) by { close(); }
                            have (old(input_buffer->offset) + 1u64) + j == ((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64) by { close(); }
                            have load<uint8>(at(loop(1).head, program::output_pointer)) == at(statement(7).statement(0).statement(0).region(6).entry, load<uint8>(at(loop(1).head, program::input_pointer))) by { close(); }
                            have at(statement(7).statement(0).statement(0).region(6).entry, load<uint8>(at(loop(1).head, program::input_pointer))) == at(loop(1).head, program::input_pointer[0]) by { close(); }
                            have program::output[j] == at(loop(1).head, program::input_pointer[0]) by {
                                rewrite(program::output + j, at(loop(1).head, program::output_pointer));
                                close();
                            }
                            have at(loop(1).head, program::input_pointer[0]) == at(loop(1).head, input_buffer->content[(old(input_buffer->offset) + 1u64) + j]) by { close(); }
                            have at(loop(1).head, input_buffer->content[((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64)]) == old(input_buffer->content[((at(loop(1).head, program::input_pointer) - input_buffer->content) as uint64)]) by { close(); }
                            have at(loop(1).head, input_buffer->content[(old(input_buffer->offset) + 1u64) + j]) == old(input_buffer->content[(input_buffer->offset + 1u64) + j]) by { close(); }
                            close();
                        }
                    }
                }
            }
        }
    }
    have ((program::input_pointer - input_buffer->content) as uint64) <= stop by { close(); }
    have input_buffer->offset < ((program::input_pointer - input_buffer->content) as uint64) by { close(); }
    have program::allocation_length == stop - input_buffer->offset by { close(); }
    have ((((program::input_pointer - input_buffer->content) as uint64) - (input_buffer->offset + 1u64)) as uint64) < ((program::allocation_length + 1u64) as uint64) by { close(); }
    have program::input_end == input_buffer->content + stop by { close(); }
    have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
    have stop < input_buffer->length by { close(); }
    have address(program::input_end) <= address(program::input_pointer) by { close(); }
    have address(input_buffer->content + stop) <= address(input_buffer->content + ((program::input_pointer - input_buffer->content) as uint64)) by {
        rewrite(input_buffer->content + stop, program::input_end);
        rewrite(input_buffer->content + ((program::input_pointer - input_buffer->content) as uint64), program::input_pointer);
        close();
    }
    apply(byte_cursor_exit(input_buffer->content, ((program::input_pointer - input_buffer->content) as uint64), stop, input_buffer->length));
    have program::input_pointer == program::input_end by { close(); }
    have program::output_pointer == program::output + (stop - (input_buffer->offset + 1u64)) by { close(); }
    step();
    have program::output_pointer[0] == 0u8 by { close(); }
    have program::output[stop - (input_buffer->offset + 1u64)] == 0u8 by { close(); }
    step();
    have program::output_pointer[0] == 0u8 by { close(); }
    step();
    have program::output_pointer[0] == 0u8 by { close(); }
    have program::input_end == input_buffer->content + stop by { close(); }
    have same_allocation(program::input_end, input_buffer->content) by { close(); }
    have ((program::input_end - input_buffer->content) as uint64) == stop by { close(); }
    step();
    have program::output_pointer[0] == 0u8 by { close(); }
    have input_buffer->offset == stop by { close(); }
    step();
    have program::output_pointer[0] == 0u8 by { close(); }
    have input_buffer->offset == stop + 1u64 by { close(); }
    have item->valuestring == (program::output as (int8 *)) by { close(); }
    have program::allocation_length == stop - old(input_buffer->offset) by { close(); }
    have to_integer(stop) + 1 <= 18446744073709551615 by { close(); }
    apply(integer::uint64_add_to_integer(stop, 1u64));
    have to_integer(input_buffer->offset) == to_integer(stop) + 1 by { close(); }
    apply(integer::uint64_subtract_to_integer(input_buffer->offset, old(input_buffer->offset)));
    have ((input_buffer->offset - old(input_buffer->offset)) as uint64) == ((program::allocation_length + 1u64) as uint64) by { close(); }
    have start == old(input_buffer->offset) by { close(); }
    have ((input_buffer->offset - start) as uint64) == ((program::allocation_length + 1u64) as uint64) by { close(); }
    have 1u64 <= input_buffer->offset - start and input_buffer->offset - start <= 2147483647u64 by { close(); }
    have (input_buffer->offset - start) - 2u64 == stop - (old(input_buffer->offset) + 1u64) by { close(); }
    have (item->valuestring as (uint8 *)) == program::output by { close(); }
    have program::output_pointer == program::output + (stop - (old(input_buffer->offset) + 1u64)) by { close(); }
    have (item->valuestring as (uint8 *)) + ((input_buffer->offset - start) - 2u64) == program::output_pointer by {
        rewrite((item->valuestring as (uint8 *)), program::output);
        rewrite((input_buffer->offset - start) - 2u64, stop - (old(input_buffer->offset) + 1u64));
        close();
    }
    have (item->valuestring as (uint8 *))[(input_buffer->offset - start) - 2u64] == 0u8 by { close(); }
    have forall (j: uint64) {
        j < ((input_buffer->offset - start) - 2u64) implies
        (item->valuestring as (uint8 *))[j] == old(input_buffer->content[(input_buffer->offset + 1u64) + j])
    } by {
        intro() {
            intro() {
                have j < stop - (old(input_buffer->offset) + 1u64) by { close(); }
                instantiate(at(statement(8).entry, forall (j: uint64) {
                    j < (((program::input_pointer - input_buffer->content) as uint64) - (old(input_buffer->offset) + 1u64)) implies
                    program::output[j] == old(input_buffer->content[(input_buffer->offset + 1u64) + j])
                }), j);
                have at(statement(8).entry, program::output[j]) == old(input_buffer->content[(input_buffer->offset + 1u64) + j]) by { close(); }
                have to_integer(old(input_buffer->offset)) + 1 <= to_integer(stop) by { close(); }
                apply(separate_copied_byte(program::output, stop, old(input_buffer->offset), j));
                have separate(at(statement(8).entry, memory(output_pointer[0])), memory(output[j])) by { close(); }
                have separate(statement(8).footprint, memory(output[j])) by { close(); }
                have at(statement(8).exit, program::output[j]) == at(statement(8).entry, program::output[j]) by { close(); }
                have separate(memory(item->type), memory(output[j])) by { close(); }
                have separate(statement(9).footprint, memory(output[j])) by { close(); }
                have at(statement(9).exit, program::output[j]) == at(statement(9).entry, program::output[j]) by { close(); }
                have separate(memory(item->valuestring), memory(output[j])) by { close(); }
                have separate(statement(10).footprint, memory(output[j])) by { close(); }
                have at(statement(10).exit, program::output[j]) == at(statement(10).entry, program::output[j]) by { close(); }
                have separate(memory(input_buffer->offset), memory(output[j])) by { close(); }
                have separate(statement(11).footprint, memory(output[j])) by { close(); }
                have at(statement(11).exit, program::output[j]) == at(statement(11).entry, program::output[j]) by { close(); }
                have separate(memory(input_buffer->offset), memory(output[j])) by { close(); }
                have separate(statement(12).footprint, memory(output[j])) by { close(); }
                have at(statement(12).exit, program::output[j]) == at(statement(12).entry, program::output[j]) by { close(); }
                have program::output[j] == at(statement(8).entry, program::output[j]) by { close(); }
                rewrite((item->valuestring as (uint8 *)), program::output);
                close();
            }
        }
    }
    step_until(function.exit);
    // Use the saved cursor to identify the terminator after return.
    have at(statement(12).exit, program::output_pointer[0]) == 0u8 by { close(); }
    have (item->valuestring as (uint8 *)) + ((input_buffer->offset - start) - 2u64) == at(statement(12).exit, program::output_pointer) by { close(); }
    have (item->valuestring as (uint8 *))[(input_buffer->offset - start) - 2u64] == 0u8 by {
        rewrite((item->valuestring as (uint8 *)) + ((input_buffer->offset - start) - 2u64), at(statement(12).exit, program::output_pointer));
        close();
    }
    have forall (j: uint64) {
        j < ((input_buffer->offset - start) - 2u64) implies
        (item->valuestring as (uint8 *))[j] == old(input_buffer->content[(input_buffer->offset + 1u64) + j])
    } by {
        intro() {
            intro() {
                instantiate(at(statement(12).exit, forall (j: uint64) {
                    j < ((input_buffer->offset - start) - 2u64) implies
                    (item->valuestring as (uint8 *))[j] == old(input_buffer->content[(input_buffer->offset + 1u64) + j])
                }), j);
                have (item->valuestring as (uint8 *)) == at(statement(12).exit, program::output) by { close(); }
                rewrite((item->valuestring as (uint8 *)), at(statement(12).exit, program::output));
                close();
            }
        }
    }
    have input_buffer->offset == stop + 1u64 by { close(); }
    have exists (end: uint64) {
        input_buffer->offset == end + 1u64 and
        old(input_buffer->offset) < end and end < old(input_buffer->length) and
        old(input_buffer->content[end]) == 34 and
        forall (k: uint64) {
            old(input_buffer->offset) < k and k < end implies
            old(input_buffer->content[k]) != 34 and old(input_buffer->content[k]) != 92
        }
    } by {
        witness(stop);
        close();
    }
}

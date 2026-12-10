verifying "arraylist.c";
import click::integer;

extern void* memmove(void* dest, const void* src, uint64 count) {
    // The rejection path must never reach this call.
    requires false;
    ensures result == dest;
}

int32 array_list_del_idx(struct array_list *arr, uint64 idx, uint64 count) {
    views arr->length;
    requires idx >= arr->length or to_integer(idx) + to_integer(count) > to_integer(arr->length);
    ensures result == -1;
    ensures arr->length == old(arr->length);
} by {
    apply(integer::uint64_subtract_to_integer(18446744073709551615u64, count));
    step();
    step();
    branch {
        true => { step_until(function.exit); }
        false => {}
    }
    have idx <= 18446744073709551615u64 - count by { close(); }
    have to_integer(idx) + to_integer(count) <= 18446744073709551615 by { close(); }
    apply(integer::uint64_add_to_integer(idx, count));
    step();
    have to_integer(program::stop) == to_integer(idx) + to_integer(count) by { close(); }
    if idx >= arr->length {
        step_until(function.exit);
    } else {
        have program::stop > arr->length by { close(); }
        step_until(function.exit);
    }
}

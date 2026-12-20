// A range fold with an Integer accumulator. The prefix names the index type.
// Use last on a nonempty range, append to extend an existing prefix.

theorem int32_empty(lo: int32, hi: int32, init: Integer, step: fn(Integer, int32) -> Integer) {
    requires hi <= lo;
    ensures (lo..hi).fold(init, step) == init by {
        apply(integer_range_fold_empty((lo..hi).fold(init, step)));
    }
}

theorem int32_append(lo: int32, hi: int32, init: Integer, step: fn(Integer, int32) -> Integer) {
    requires lo <= hi;
    requires hi < 2147483647;
    ensures (lo..hi + 1).fold(init, step) == step((lo..hi).fold(init, step), hi) by {
        apply(integer_range_fold_append((lo..hi).fold(init, step)));
    }
}

theorem int32_last(lo: int32, hi: int32, init: Integer, step: fn(Integer, int32) -> Integer) {
    requires lo < hi;
    ensures (lo..hi).fold(init, step) == step((lo..hi - 1).fold(init, step), hi - 1) by {
        apply(integer_range_fold_append((lo..hi - 1).fold(init, step)));
    }
}

theorem uint64_empty(lo: uint64, hi: uint64, init: Integer, step: fn(Integer, uint64) -> Integer) {
    requires hi <= lo;
    ensures (lo..hi).fold(init, step) == init by {
        apply(integer_range_fold_empty((lo..hi).fold(init, step)));
    }
}

theorem uint64_append(lo: uint64, hi: uint64, init: Integer, step: fn(Integer, uint64) -> Integer) {
    requires lo <= hi;
    requires hi < 18446744073709551615u64;
    ensures (lo..hi + 1u64).fold(init, step) == step((lo..hi).fold(init, step), hi) by {
        apply(integer_range_fold_append((lo..hi).fold(init, step)));
    }
}

theorem uint64_last(lo: uint64, hi: uint64, init: Integer, step: fn(Integer, uint64) -> Integer) {
    requires lo < hi;
    ensures (lo..hi).fold(init, step) == step((lo..hi - 1u64).fold(init, step), hi - 1u64) by {
        apply(integer_range_fold_append((lo..hi - 1u64).fold(init, step)));
    }
}

theorem integer_empty(lo: Integer, hi: Integer, init: Integer, step: fn(Integer, Integer) -> Integer) {
    requires hi <= lo;
    ensures (lo..hi).fold(init, step) == init by {
        apply(integer_range_fold_empty((lo..hi).fold(init, step)));
    }
}

theorem integer_append(lo: Integer, hi: Integer, init: Integer, step: fn(Integer, Integer) -> Integer) {
    requires lo <= hi;
    ensures (lo..hi + 1).fold(init, step) == step((lo..hi).fold(init, step), hi) by {
        apply(integer_range_fold_append((lo..hi).fold(init, step)));
    }
}

theorem integer_last(lo: Integer, hi: Integer, init: Integer, step: fn(Integer, Integer) -> Integer) {
    requires lo < hi;
    ensures (lo..hi).fold(init, step) == step((lo..hi - 1).fold(init, step), hi - 1) by {
        apply(integer_range_fold_append((lo..hi - 1).fold(init, step)));
        have hi - 1 + 1 == hi;
    }
}

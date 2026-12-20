# Range fold library laws for each index type

Each example uses the public theorem with an explicitly typed accumulator.

```click
import click::fold;

theorem use_int32_empty(lo: int32, hi: int32, init: Integer, step: fn(Integer, int32) -> Integer) {
    requires hi <= lo;
    ensures (lo..hi).fold(init, step) == init by {
        apply(fold::int32_empty(lo, hi, init, step));
    }
}

theorem use_int32_append(lo: int32, hi: int32, init: Integer, step: fn(Integer, int32) -> Integer) {
    requires lo <= hi;
    requires hi < 2147483647;
    ensures (lo..hi + 1).fold(init, step) == step((lo..hi).fold(init, step), hi) by {
        apply(fold::int32_append(lo, hi, init, step));
    }
}

theorem use_int32_last(lo: int32, hi: int32, init: Integer, step: fn(Integer, int32) -> Integer) {
    requires lo < hi;
    ensures (lo..hi).fold(init, step) == step((lo..hi - 1).fold(init, step), hi - 1) by {
        apply(fold::int32_last(lo, hi, init, step));
    }
}

theorem use_uint64_empty(lo: uint64, hi: uint64, init: Integer, step: fn(Integer, uint64) -> Integer) {
    requires hi <= lo;
    ensures (lo..hi).fold(init, step) == init by {
        apply(fold::uint64_empty(lo, hi, init, step));
    }
}

theorem use_uint64_append(lo: uint64, hi: uint64, init: Integer, step: fn(Integer, uint64) -> Integer) {
    requires lo <= hi;
    requires hi < 18446744073709551615u64;
    ensures (lo..hi + 1u64).fold(init, step) == step((lo..hi).fold(init, step), hi) by {
        apply(fold::uint64_append(lo, hi, init, step));
    }
}

theorem use_uint64_last(lo: uint64, hi: uint64, init: Integer, step: fn(Integer, uint64) -> Integer) {
    requires lo < hi;
    ensures (lo..hi).fold(init, step) == step((lo..hi - 1u64).fold(init, step), hi - 1u64) by {
        apply(fold::uint64_last(lo, hi, init, step));
    }
}

theorem use_integer_empty(lo: Integer, hi: Integer, init: Integer, step: fn(Integer, Integer) -> Integer) {
    requires hi <= lo;
    ensures (lo..hi).fold(init, step) == init by {
        apply(fold::integer_empty(lo, hi, init, step));
    }
}

theorem use_integer_append(lo: Integer, hi: Integer, init: Integer, step: fn(Integer, Integer) -> Integer) {
    requires lo <= hi;
    ensures (lo..hi + 1).fold(init, step) == step((lo..hi).fold(init, step), hi) by {
        apply(fold::integer_append(lo, hi, init, step));
    }
}

theorem use_integer_last(lo: Integer, hi: Integer, init: Integer, step: fn(Integer, Integer) -> Integer) {
    requires lo < hi;
    ensures (lo..hi).fold(init, step) == step((lo..hi - 1).fold(init, step), hi - 1) by {
        apply(fold::integer_last(lo, hi, init, step));
    }
}
```

```expect
pass
```

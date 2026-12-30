// Byte ranges are measured as C measures them: an index or count is a
// `size_t`. `bytes::count` keeps 32-bit bounds: a C-valued fold over `size_t`
// indices is not yet evaluated (bugs/uint64-c-valued-range-fold-drops-every-path.md).
function count(bytes: uint8[], lo: int32, hi: int32, value: uint8) -> int32 {
    (lo..hi).fold(0, |acc, k| {
        acc + if bytes[k] == value { 1 } else { 0 }
    })
}

// A representation is a sequence of byte fragments. These laws use
// array references so each argument keeps its selected memory version.
// They never turn equality of numeric bytes into fragment equality.
axiom representation_empty(a: uint8[], x: uint64, b: uint8[], y: uint64) {
    ensures representation(a[x..x]) == representation(b[y..y]);
}

axiom representation_slice(a: uint8[], b: uint8[], lo: uint64, hi: uint64, start: uint64, end: uint64) {
    requires lo <= start;
    requires start <= end;
    requires end <= hi;
    requires representation(a[lo..hi]) == representation(b[lo..hi]);
    ensures representation(a[start..end]) == representation(b[start..end]);
}

axiom representation_join(a: uint8[], b: uint8[], lo: uint64, mid: uint64, hi: uint64) {
    requires lo <= mid;
    requires mid <= hi;
    requires representation(a[lo..mid]) == representation(b[lo..mid]);
    requires representation(a[mid..hi]) == representation(b[mid..hi]);
    ensures representation(a[lo..hi]) == representation(b[lo..hi]);
}

// A range that starts at `k` is the range from 0 of the array shifted by `k`.
// `k <= k + n` would compare exact integers and hold even where `k + n` wraps.
axiom representation_shift(a: uint8[], k: uint64, n: uint64) {
    requires to_integer(k) <= to_integer(k + n);
    ensures representation(a + k, 0u64, n) == representation(a, k, k + n);
}

// The value of type `T` that a snapshot stores, and whether all of it was
// written. A snapshot records for each byte whether it was written, and a typed
// read depends only on the stored fragments and the type. So equal snapshots
// decode to equal values and agree on whether a read is defined, whatever put
// the bytes there.
// The laws cover the types whose whole value is in their own bytes, and no
// others: a library value such as `Vec<T>` also stands for its heap contents.
function decode<T>(r: Representation) -> T;
function written<T>(r: Representation) -> Bool;

axiom decode_signed<T: intn>(p: T*) {
    ensures p[0] == bytes::decode<T>(representation((p as Pointer) as (uint8*), 0u64, sizeof(T)));
    ensures defined(p[0]) implies bytes::written<T>(representation((p as Pointer) as (uint8*), 0u64, sizeof(T)));
    ensures bytes::written<T>(representation((p as Pointer) as (uint8*), 0u64, sizeof(T))) implies defined(p[0]);
}

axiom decode_unsigned<T: uintn>(p: T*) {
    ensures p[0] == bytes::decode<T>(representation((p as Pointer) as (uint8*), 0u64, sizeof(T)));
    ensures defined(p[0]) implies bytes::written<T>(representation((p as Pointer) as (uint8*), 0u64, sizeof(T)));
    ensures bytes::written<T>(representation((p as Pointer) as (uint8*), 0u64, sizeof(T))) implies defined(p[0]);
}

axiom decode_pointer<T>(p: T**) {
    ensures p[0] == bytes::decode<T*>(representation((p as Pointer) as (uint8*), 0u64, 8u64));
    ensures defined(p[0]) implies bytes::written<T*>(representation((p as Pointer) as (uint8*), 0u64, 8u64));
    ensures bytes::written<T*>(representation((p as Pointer) as (uint8*), 0u64, 8u64)) implies defined(p[0]);
}

// An integer may be read exactly when each of its bytes may. A pointer's bytes
// may be read when the pointer may; written bytes do not make a pointer.
axiom defined_signed<T: intn>(p: T*) {
    ensures defined(p[0]) implies
        forall (k: uint64) { 0u64 <= k and k < sizeof(T) implies defined(((p as Pointer) as (uint8*))[k]) };
    ensures (forall (k: uint64) { 0u64 <= k and k < sizeof(T) implies defined(((p as Pointer) as (uint8*))[k]) })
        implies defined(p[0]);
}

axiom defined_unsigned<T: uintn>(p: T*) {
    ensures defined(p[0]) implies
        forall (k: uint64) { 0u64 <= k and k < sizeof(T) implies defined(((p as Pointer) as (uint8*))[k]) };
    ensures (forall (k: uint64) { 0u64 <= k and k < sizeof(T) implies defined(((p as Pointer) as (uint8*))[k]) })
        implies defined(p[0]);
}

axiom defined_pointer<T>(p: T**) {
    ensures defined(p[0]) implies
        forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined(((p as Pointer) as (uint8*))[k]) };
}

// The value a word's four bytes make, read as numbers.
axiom uint32_little_endian(p: uint32*) {
    requires little_endian();
    requires defined(p[0]);
    ensures to_integer(p[0]) ==
        to_integer((p as (uint8*))[0]) + 256 * to_integer((p as (uint8*))[1]) +
        65536 * to_integer((p as (uint8*))[2]) + 16777216 * to_integer((p as (uint8*))[3]);
}

// Equal snapshots hold equal bytes. The converse is not a law: equal numbers
// do not show equal pointer origins.
theorem representation_byte(a: uint8[], b: uint8[], lo: uint64, hi: uint64, i: uint64) {
    requires lo <= i;
    requires i < hi;
    requires representation(a[lo..hi]) == representation(b[lo..hi]);
    ensures a[i] == b[i] by {
        have i <= i + 1u64;
        have i + 1u64 <= hi;
        apply(bytes::representation_slice(a, b, lo, hi, i, i + 1u64));
        apply(bytes::representation_shift(a, i, 1u64));
        apply(bytes::representation_shift(b, i, 1u64));
        apply(bytes::decode_unsigned(a + i));
        apply(bytes::decode_unsigned(b + i));
        close();
    }
}

// The `m` bytes at `k` of two equal ranges are equal ranges themselves.
theorem representation_part(a: uint8[], b: uint8[], n: uint64, k: uint64, m: uint64) {
    requires to_integer(k) + to_integer(m) <= to_integer(n);
    requires representation(a[0u64..n]) == representation(b[0u64..n]);
    ensures representation(a + k, 0u64, m) == representation(b + k, 0u64, m) by {
        have to_integer(k) <= to_integer(k + m) by { close(); }
        have k <= k + m by { close(); }
        have k + m <= n by { close(); }
        apply(bytes::representation_slice(a, b, 0u64, n, k, k + m));
        apply(bytes::representation_shift(a, k, m));
        apply(bytes::representation_shift(b, k, m));
        close();
    }
}

// A part of a written range is written.
theorem written_part(p: uint8[], n: uint64, k: uint64, m: uint64) {
    requires to_integer(k) + to_integer(m) <= to_integer(n);
    requires forall (j: uint64) { 0u64 <= j and j < n implies defined(p[j]) };
    ensures forall (j: uint64) { 0u64 <= j and j < m implies defined((p + k)[j]) } by {
        intro() {
            intro() {
                have 0u64 <= k + j and to_integer(k + j) < to_integer(n) by { close(); }
                instantiate(forall (j: uint64) { 0u64 <= j and j < n implies defined(p[j]) }, k + j);
                have p + (k + j) == (p + k) + j by { close(); }
                close();
            }
        }
    }
}

// A byte copied from a written one is written.
theorem copied_byte(p: uint8[], q: uint8[], n: uint64, k: uint64) {
    requires representation(p[0u64..n]) == representation(q[0u64..n]);
    requires k < n;
    requires defined(q[k]);
    ensures defined(p[k]) by {
        have to_integer(k) + to_integer(1u64) <= to_integer(n) by { close(); }
        apply(bytes::representation_part(p, q, n, k, 1u64));
        apply(bytes::decode_unsigned(q + k));
        apply(bytes::decode_unsigned(p + k));
        close();
    }
}

// Bytes copied from written ones are written, in a range of any length.
theorem copied_bytes(p: uint8[], q: uint8[], n: uint64) {
    requires representation(p[0u64..n]) == representation(q[0u64..n]);
    requires forall (k: uint64) { 0u64 <= k and k < n implies defined(q[k]) };
    ensures forall (k: uint64) { 0u64 <= k and k < n implies defined(p[k]) } by {
        intro() {
            intro() {
                instantiate(forall (k: uint64) { 0u64 <= k and k < n implies defined(q[k]) }, k);
                apply(bytes::copied_byte(p, q, n, k));
                close();
            }
        }
    }
}

predicate equal(left: uint8[], left_lo: uint64, right: uint8[], right_lo: uint64, len: uint64) {
    (0u64..len).all(|k| {
        left[left_lo + k] == right[right_lo + k]
    })
}

predicate equal_range(left: uint8[], right: uint8[], lo: uint64, hi: uint64) {
    (lo..hi).all(|k| {
        left[k] == right[k]
    })
}

predicate all_equal(bytes: uint8[], lo: uint64, hi: uint64, value: uint8) {
    (lo..hi).all(|k| {
        bytes[k] == value
    })
}

predicate contains(bytes: uint8[], lo: uint64, hi: uint64, value: uint8) {
    (lo..hi).any(|k| {
        bytes[k] == value
    })
}

predicate all_not_equal(bytes: uint8[], lo: uint64, hi: uint64, value: uint8) {
    (lo..hi).all(|k| {
        bytes[k] != value
    })
}

// The sign of a byte comparison follows its first differing unsigned byte.
predicate comparison(left: uint8[], right: uint8[], length: uint64, cmp: int32) {
    (cmp == 0 implies bytes::equal(left, 0u64, right, 0u64, length)) and
    (cmp != 0 implies not bytes::equal(left, 0u64, right, 0u64, length)) and
    forall (k: uint64) {
        k < length and bytes::equal_range(left, right, 0u64, k) implies
            (left[k] < right[k] implies cmp < 0) and
            (right[k] < left[k] implies cmp > 0)
    }
}

theorem comparison_negative_after_prefix(left: uint8[], right: uint8[], length: uint64, first: uint64, cmp: int32) {
    requires bytes::comparison(left, right, length, cmp);
    requires first < length;
    requires bytes::equal_range(left, right, 0u64, first);
    requires left[first] < right[first];
    ensures cmp < 0 by {
        reveal(bytes::comparison(left, right, length, cmp));
        instantiate(forall (k: uint64) {
            k < length and bytes::equal_range(left, right, 0u64, k) implies
                (left[k] < right[k] implies cmp < 0) and
                (right[k] < left[k] implies cmp > 0)
        }, first);
        close();
    }
}

theorem comparison_positive_after_prefix(left: uint8[], right: uint8[], length: uint64, first: uint64, cmp: int32) {
    requires bytes::comparison(left, right, length, cmp);
    requires first < length;
    requires bytes::equal_range(left, right, 0u64, first);
    requires right[first] < left[first];
    ensures cmp > 0 by {
        reveal(bytes::comparison(left, right, length, cmp));
        instantiate(forall (k: uint64) {
            k < length and bytes::equal_range(left, right, 0u64, k) implies
                (left[k] < right[k] implies cmp < 0) and
                (right[k] < left[k] implies cmp > 0)
        }, first);
        close();
    }
}

theorem comparison_zero_when_equal(left: uint8[], right: uint8[], length: uint64, cmp: int32) {
    requires bytes::comparison(left, right, length, cmp);
    requires bytes::equal(left, 0u64, right, 0u64, length);
    ensures cmp == 0 by {
        reveal(bytes::comparison(left, right, length, cmp));
        close();
    }
}

// Length-delimited content ignores pointer identity. An embedded zero is a byte.
predicate same_content(left: uint8[], left_len: uint64, right: uint8[], right_len: uint64) {
    left_len == right_len and bytes::equal(left, 0u64, right, 0u64, left_len)
}

theorem same_content_length(left: uint8[], n: uint64, right: uint8[], m: uint64) {
    requires bytes::same_content(left, n, right, m);
    ensures n == m by {
        reveal(bytes::same_content(left, n, right, m));
        close();
    }
}

theorem same_content_byte(left: uint8[], n: uint64, right: uint8[], m: uint64, i: uint64) {
    requires bytes::same_content(left, n, right, m);
    requires i < n;
    ensures left[i] == right[i] by {
        reveal(bytes::same_content(left, n, right, m));
        reveal(bytes::equal(left, 0u64, right, 0u64, n));
        instantiate((0u64..n).all(|k| { left[0u64 + k] == right[0u64 + k] }), i);
        close();
    }
}

// The five ASCII whitespace bytes used by Rust and the Infra standard.
// Vertical tab (11) is deliberately excluded.
predicate ascii_whitespace(b: uint8) {
    b == 9u8 or b == 10u8 or b == 12u8 or b == 13u8 or b == 32u8
}

predicate ascii_trim(data: uint8[], len: uint64, lo: uint64, hi: uint64) {
    lo <= hi and hi <= len and
    (forall (i: uint64) { i < lo implies bytes::ascii_whitespace(data[i]) }) and
    (forall (i: uint64) { hi <= i and i < len implies bytes::ascii_whitespace(data[i]) }) and
    (lo == hi or
        (not bytes::ascii_whitespace(data[lo]) and not bytes::ascii_whitespace(data[hi - 1u64])))
}

predicate starts_with(data: uint8[], len: uint64, pattern: uint8[], n: uint64) {
    n <= len and bytes::equal(data, 0u64, pattern, 0u64, n)
}

predicate ends_with(data: uint8[], len: uint64, pattern: uint8[], n: uint64) {
    n <= len and bytes::equal(data, len - n, pattern, 0u64, n)
}

predicate ascii_digit(b: uint8) {
    48u8 <= b and b <= 57u8
}

function decimal_value(data: uint8[], end: uint64) -> Integer {
    (0u64..end).fold(0, |acc, k| {
        acc * 10 + (to_integer(data[k]) - 48)
    })
}

predicate decimal_u32_prefix(data: uint8[], n: uint64) {
    (forall (k: uint64) {
        k < n implies bytes::ascii_digit(data[k]) and bytes::decimal_value(data, k + 1u64) <= 4294967295
    })
}

predicate valid_decimal_u32(data: uint8[], n: uint64) {
    n != 0u64 and bytes::decimal_u32_prefix(data, n)
}

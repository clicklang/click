// Total conversions between a logical value and its inclusive interval.
function clip(n: Integer, l: Integer, h: Integer) -> Integer {
    if n < l { l } else { if n > h { h } else { n } }
}

theorem clip_inside(n: Integer, l: Integer, h: Integer) {
    requires l <= n;
    requires n <= h;
    ensures int_range::clip(n, l, h) == n by {
        reveal(int_range::clip(n, l, h));
        have not (n < l) by { close(); }
        have not (n > h) by { close(); }
        have (if n > h { h } else { n }) == n by { close(); }
        have (if n < l { l } else { if n > h { h } else { n } }) ==
            (if n > h { h } else { n }) by { close(); }
        close();
    }
}

theorem clip_range(x: Integer, l: Integer, h: Integer) {
    requires l <= h;
    ensures l <= int_range::clip(x, l, h) by {
        reveal(int_range::clip(x, l, h));
        if x < l { close(); } else {
            if x > h { close(); } else { close(); }
        }
    }
    ensures int_range::clip(x, l, h) <= h by {
        reveal(int_range::clip(x, l, h));
        if x < l { close(); } else {
            if x > h { close(); } else { close(); }
        }
    }
}

bound IntRange<T> {
    function lo() -> Integer;
    function hi() -> Integer;
    function value(x: T) -> Integer;
    function clamp(n: Integer) -> T;

    law limits() {
        ensures lo() <= hi();
    }
    law read(n: Integer) {
        ensures value(clamp(n)) == int_range::clip(n, lo(), hi());
    }
    law rebuild(x: T) {
        ensures clamp(value(x)) == x;
    }
}

function lo_int8() -> Integer { -128 }
function hi_int8() -> Integer { 127 }
function clamp_int8(n: Integer) -> int8 {
    to_int8(int_range::clip(n, -128, 127))
}

theorem limits_int8() {
    ensures int_range::lo_int8() <= int_range::hi_int8() by {
        reveal(int_range::lo_int8());
        reveal(int_range::hi_int8());
        close();
    }
}

theorem read_int8(n: Integer) {
    ensures to_integer(int_range::clamp_int8(n)) == int_range::clip(n, int_range::lo_int8(), int_range::hi_int8()) by {
        reveal(int_range::lo_int8());
        reveal(int_range::hi_int8());
        rewrite(int_range::lo_int8(), (-128 : Integer));
        rewrite(int_range::hi_int8(), (127 : Integer));
        apply(int_range::clip_range(n, -128, 127));
        have to_integer(to_int8(int_range::clip(n, -128, 127))) == int_range::clip(n, -128, 127);
        reveal(int_range::clamp_int8(n));
        close();
    }
}

theorem rebuild_int8(x: int8) {
    ensures int_range::clamp_int8(to_integer(x)) == x by {
        reveal(int_range::lo_int8());
        reveal(int_range::hi_int8());
        have int_range::lo_int8() <= to_integer(x);
        have to_integer(x) <= int_range::hi_int8();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_int8(), int_range::hi_int8()));
        apply(int_range::read_int8(to_integer(x)));
        have to_integer(int_range::clamp_int8(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<int8> {
    function lo = int_range::lo_int8;
    function hi = int_range::hi_int8;
    function value = to_integer;
    function clamp = int_range::clamp_int8;
    law limits = int_range::limits_int8;
    law read = int_range::read_int8;
    law rebuild = int_range::rebuild_int8;
}

function lo_int16() -> Integer { -32768 }
function hi_int16() -> Integer { 32767 }
function clamp_int16(n: Integer) -> int16 {
    to_int16(int_range::clip(n, -32768, 32767))
}

theorem limits_int16() {
    ensures int_range::lo_int16() <= int_range::hi_int16() by {
        reveal(int_range::lo_int16());
        reveal(int_range::hi_int16());
        close();
    }
}

theorem read_int16(n: Integer) {
    ensures to_integer(int_range::clamp_int16(n)) == int_range::clip(n, int_range::lo_int16(), int_range::hi_int16()) by {
        reveal(int_range::lo_int16());
        reveal(int_range::hi_int16());
        rewrite(int_range::lo_int16(), (-32768 : Integer));
        rewrite(int_range::hi_int16(), (32767 : Integer));
        apply(int_range::clip_range(n, -32768, 32767));
        have to_integer(to_int16(int_range::clip(n, -32768, 32767))) == int_range::clip(n, -32768, 32767);
        reveal(int_range::clamp_int16(n));
        close();
    }
}

theorem rebuild_int16(x: int16) {
    ensures int_range::clamp_int16(to_integer(x)) == x by {
        reveal(int_range::lo_int16());
        reveal(int_range::hi_int16());
        have int_range::lo_int16() <= to_integer(x);
        have to_integer(x) <= int_range::hi_int16();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_int16(), int_range::hi_int16()));
        apply(int_range::read_int16(to_integer(x)));
        have to_integer(int_range::clamp_int16(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<int16> {
    function lo = int_range::lo_int16;
    function hi = int_range::hi_int16;
    function value = to_integer;
    function clamp = int_range::clamp_int16;
    law limits = int_range::limits_int16;
    law read = int_range::read_int16;
    law rebuild = int_range::rebuild_int16;
}

function lo_int32() -> Integer { -2147483648 }
function hi_int32() -> Integer { 2147483647 }
function clamp_int32(n: Integer) -> int32 {
    to_int32(int_range::clip(n, -2147483648, 2147483647))
}

theorem limits_int32() {
    ensures int_range::lo_int32() <= int_range::hi_int32() by {
        reveal(int_range::lo_int32());
        reveal(int_range::hi_int32());
        close();
    }
}

theorem read_int32(n: Integer) {
    ensures to_integer(int_range::clamp_int32(n)) == int_range::clip(n, int_range::lo_int32(), int_range::hi_int32()) by {
        reveal(int_range::lo_int32());
        reveal(int_range::hi_int32());
        rewrite(int_range::lo_int32(), (-2147483648 : Integer));
        rewrite(int_range::hi_int32(), (2147483647 : Integer));
        apply(int_range::clip_range(n, -2147483648, 2147483647));
        have to_integer(to_int32(int_range::clip(n, -2147483648, 2147483647))) == int_range::clip(n, -2147483648, 2147483647);
        reveal(int_range::clamp_int32(n));
        close();
    }
}

theorem rebuild_int32(x: int32) {
    ensures int_range::clamp_int32(to_integer(x)) == x by {
        reveal(int_range::lo_int32());
        reveal(int_range::hi_int32());
        have int_range::lo_int32() <= to_integer(x);
        have to_integer(x) <= int_range::hi_int32();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_int32(), int_range::hi_int32()));
        apply(int_range::read_int32(to_integer(x)));
        have to_integer(int_range::clamp_int32(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<int32> {
    function lo = int_range::lo_int32;
    function hi = int_range::hi_int32;
    function value = to_integer;
    function clamp = int_range::clamp_int32;
    law limits = int_range::limits_int32;
    law read = int_range::read_int32;
    law rebuild = int_range::rebuild_int32;
}

function lo_int64() -> Integer { -9223372036854775808 }
function hi_int64() -> Integer { 9223372036854775807 }
function clamp_int64(n: Integer) -> int64 {
    to_int64(int_range::clip(n, -9223372036854775808, 9223372036854775807))
}

theorem limits_int64() {
    ensures int_range::lo_int64() <= int_range::hi_int64() by {
        reveal(int_range::lo_int64());
        reveal(int_range::hi_int64());
        close();
    }
}

theorem read_int64(n: Integer) {
    ensures to_integer(int_range::clamp_int64(n)) == int_range::clip(n, int_range::lo_int64(), int_range::hi_int64()) by {
        reveal(int_range::lo_int64());
        reveal(int_range::hi_int64());
        rewrite(int_range::lo_int64(), (-9223372036854775808 : Integer));
        rewrite(int_range::hi_int64(), (9223372036854775807 : Integer));
        apply(int_range::clip_range(n, -9223372036854775808, 9223372036854775807));
        have to_integer(to_int64(int_range::clip(n, -9223372036854775808, 9223372036854775807))) == int_range::clip(n, -9223372036854775808, 9223372036854775807);
        reveal(int_range::clamp_int64(n));
        close();
    }
}

theorem rebuild_int64(x: int64) {
    ensures int_range::clamp_int64(to_integer(x)) == x by {
        reveal(int_range::lo_int64());
        reveal(int_range::hi_int64());
        have int_range::lo_int64() <= to_integer(x);
        have to_integer(x) <= int_range::hi_int64();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_int64(), int_range::hi_int64()));
        apply(int_range::read_int64(to_integer(x)));
        have to_integer(int_range::clamp_int64(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<int64> {
    function lo = int_range::lo_int64;
    function hi = int_range::hi_int64;
    function value = to_integer;
    function clamp = int_range::clamp_int64;
    law limits = int_range::limits_int64;
    law read = int_range::read_int64;
    law rebuild = int_range::rebuild_int64;
}

function lo_int128() -> Integer { -170141183460469231731687303715884105728 }
function hi_int128() -> Integer { 170141183460469231731687303715884105727 }
function clamp_int128(n: Integer) -> int128 {
    to_int128(int_range::clip(n, -170141183460469231731687303715884105728, 170141183460469231731687303715884105727))
}

theorem limits_int128() {
    ensures int_range::lo_int128() <= int_range::hi_int128() by {
        reveal(int_range::lo_int128());
        reveal(int_range::hi_int128());
        close();
    }
}

theorem read_int128(n: Integer) {
    ensures to_integer(int_range::clamp_int128(n)) == int_range::clip(n, int_range::lo_int128(), int_range::hi_int128()) by {
        reveal(int_range::lo_int128());
        reveal(int_range::hi_int128());
        rewrite(int_range::lo_int128(), (-170141183460469231731687303715884105728 : Integer));
        rewrite(int_range::hi_int128(), (170141183460469231731687303715884105727 : Integer));
        apply(int_range::clip_range(n, -170141183460469231731687303715884105728, 170141183460469231731687303715884105727));
        have to_integer(to_int128(int_range::clip(n, -170141183460469231731687303715884105728, 170141183460469231731687303715884105727))) == int_range::clip(n, -170141183460469231731687303715884105728, 170141183460469231731687303715884105727);
        reveal(int_range::clamp_int128(n));
        close();
    }
}

theorem rebuild_int128(x: int128) {
    ensures int_range::clamp_int128(to_integer(x)) == x by {
        reveal(int_range::lo_int128());
        reveal(int_range::hi_int128());
        have int_range::lo_int128() <= to_integer(x);
        have to_integer(x) <= int_range::hi_int128();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_int128(), int_range::hi_int128()));
        apply(int_range::read_int128(to_integer(x)));
        have to_integer(int_range::clamp_int128(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<int128> {
    function lo = int_range::lo_int128;
    function hi = int_range::hi_int128;
    function value = to_integer;
    function clamp = int_range::clamp_int128;
    law limits = int_range::limits_int128;
    law read = int_range::read_int128;
    law rebuild = int_range::rebuild_int128;
}

function lo_uint8() -> Integer { 0 }
function hi_uint8() -> Integer { 255 }
function clamp_uint8(n: Integer) -> uint8 {
    to_uint8(int_range::clip(n, 0, 255))
}

theorem limits_uint8() {
    ensures int_range::lo_uint8() <= int_range::hi_uint8() by {
        reveal(int_range::lo_uint8());
        reveal(int_range::hi_uint8());
        close();
    }
}

theorem read_uint8(n: Integer) {
    ensures to_integer(int_range::clamp_uint8(n)) == int_range::clip(n, int_range::lo_uint8(), int_range::hi_uint8()) by {
        reveal(int_range::lo_uint8());
        reveal(int_range::hi_uint8());
        rewrite(int_range::lo_uint8(), (0 : Integer));
        rewrite(int_range::hi_uint8(), (255 : Integer));
        apply(int_range::clip_range(n, 0, 255));
        have to_integer(to_uint8(int_range::clip(n, 0, 255))) == int_range::clip(n, 0, 255);
        reveal(int_range::clamp_uint8(n));
        close();
    }
}

theorem rebuild_uint8(x: uint8) {
    ensures int_range::clamp_uint8(to_integer(x)) == x by {
        reveal(int_range::lo_uint8());
        reveal(int_range::hi_uint8());
        have int_range::lo_uint8() <= to_integer(x);
        have to_integer(x) <= int_range::hi_uint8();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_uint8(), int_range::hi_uint8()));
        apply(int_range::read_uint8(to_integer(x)));
        have to_integer(int_range::clamp_uint8(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<uint8> {
    function lo = int_range::lo_uint8;
    function hi = int_range::hi_uint8;
    function value = to_integer;
    function clamp = int_range::clamp_uint8;
    law limits = int_range::limits_uint8;
    law read = int_range::read_uint8;
    law rebuild = int_range::rebuild_uint8;
}

function lo_uint16() -> Integer { 0 }
function hi_uint16() -> Integer { 65535 }
function clamp_uint16(n: Integer) -> uint16 {
    to_uint16(int_range::clip(n, 0, 65535))
}

theorem limits_uint16() {
    ensures int_range::lo_uint16() <= int_range::hi_uint16() by {
        reveal(int_range::lo_uint16());
        reveal(int_range::hi_uint16());
        close();
    }
}

theorem read_uint16(n: Integer) {
    ensures to_integer(int_range::clamp_uint16(n)) == int_range::clip(n, int_range::lo_uint16(), int_range::hi_uint16()) by {
        reveal(int_range::lo_uint16());
        reveal(int_range::hi_uint16());
        rewrite(int_range::lo_uint16(), (0 : Integer));
        rewrite(int_range::hi_uint16(), (65535 : Integer));
        apply(int_range::clip_range(n, 0, 65535));
        have to_integer(to_uint16(int_range::clip(n, 0, 65535))) == int_range::clip(n, 0, 65535);
        reveal(int_range::clamp_uint16(n));
        close();
    }
}

theorem rebuild_uint16(x: uint16) {
    ensures int_range::clamp_uint16(to_integer(x)) == x by {
        reveal(int_range::lo_uint16());
        reveal(int_range::hi_uint16());
        have int_range::lo_uint16() <= to_integer(x);
        have to_integer(x) <= int_range::hi_uint16();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_uint16(), int_range::hi_uint16()));
        apply(int_range::read_uint16(to_integer(x)));
        have to_integer(int_range::clamp_uint16(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<uint16> {
    function lo = int_range::lo_uint16;
    function hi = int_range::hi_uint16;
    function value = to_integer;
    function clamp = int_range::clamp_uint16;
    law limits = int_range::limits_uint16;
    law read = int_range::read_uint16;
    law rebuild = int_range::rebuild_uint16;
}

function lo_uint32() -> Integer { 0 }
function hi_uint32() -> Integer { 4294967295 }
function clamp_uint32(n: Integer) -> uint32 {
    to_uint32(int_range::clip(n, 0, 4294967295))
}

theorem limits_uint32() {
    ensures int_range::lo_uint32() <= int_range::hi_uint32() by {
        reveal(int_range::lo_uint32());
        reveal(int_range::hi_uint32());
        close();
    }
}

theorem read_uint32(n: Integer) {
    ensures to_integer(int_range::clamp_uint32(n)) == int_range::clip(n, int_range::lo_uint32(), int_range::hi_uint32()) by {
        reveal(int_range::lo_uint32());
        reveal(int_range::hi_uint32());
        rewrite(int_range::lo_uint32(), (0 : Integer));
        rewrite(int_range::hi_uint32(), (4294967295 : Integer));
        apply(int_range::clip_range(n, 0, 4294967295));
        have to_integer(to_uint32(int_range::clip(n, 0, 4294967295))) == int_range::clip(n, 0, 4294967295);
        reveal(int_range::clamp_uint32(n));
        close();
    }
}

theorem rebuild_uint32(x: uint32) {
    ensures int_range::clamp_uint32(to_integer(x)) == x by {
        reveal(int_range::lo_uint32());
        reveal(int_range::hi_uint32());
        have int_range::lo_uint32() <= to_integer(x);
        have to_integer(x) <= int_range::hi_uint32();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_uint32(), int_range::hi_uint32()));
        apply(int_range::read_uint32(to_integer(x)));
        have to_integer(int_range::clamp_uint32(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<uint32> {
    function lo = int_range::lo_uint32;
    function hi = int_range::hi_uint32;
    function value = to_integer;
    function clamp = int_range::clamp_uint32;
    law limits = int_range::limits_uint32;
    law read = int_range::read_uint32;
    law rebuild = int_range::rebuild_uint32;
}

function lo_uint64() -> Integer { 0 }
function hi_uint64() -> Integer { 18446744073709551615 }
function clamp_uint64(n: Integer) -> uint64 {
    to_uint64(int_range::clip(n, 0, 18446744073709551615))
}

theorem limits_uint64() {
    ensures int_range::lo_uint64() <= int_range::hi_uint64() by {
        reveal(int_range::lo_uint64());
        reveal(int_range::hi_uint64());
        close();
    }
}

theorem read_uint64(n: Integer) {
    ensures to_integer(int_range::clamp_uint64(n)) == int_range::clip(n, int_range::lo_uint64(), int_range::hi_uint64()) by {
        reveal(int_range::lo_uint64());
        reveal(int_range::hi_uint64());
        rewrite(int_range::lo_uint64(), (0 : Integer));
        rewrite(int_range::hi_uint64(), (18446744073709551615 : Integer));
        apply(int_range::clip_range(n, 0, 18446744073709551615));
        have to_integer(to_uint64(int_range::clip(n, 0, 18446744073709551615))) == int_range::clip(n, 0, 18446744073709551615);
        reveal(int_range::clamp_uint64(n));
        close();
    }
}

theorem rebuild_uint64(x: uint64) {
    ensures int_range::clamp_uint64(to_integer(x)) == x by {
        reveal(int_range::lo_uint64());
        reveal(int_range::hi_uint64());
        have int_range::lo_uint64() <= to_integer(x);
        have to_integer(x) <= int_range::hi_uint64();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_uint64(), int_range::hi_uint64()));
        apply(int_range::read_uint64(to_integer(x)));
        have to_integer(int_range::clamp_uint64(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<uint64> {
    function lo = int_range::lo_uint64;
    function hi = int_range::hi_uint64;
    function value = to_integer;
    function clamp = int_range::clamp_uint64;
    law limits = int_range::limits_uint64;
    law read = int_range::read_uint64;
    law rebuild = int_range::rebuild_uint64;
}

function lo_uint128() -> Integer { 0 }
function hi_uint128() -> Integer { 340282366920938463463374607431768211455 }
function clamp_uint128(n: Integer) -> uint128 {
    to_uint128(int_range::clip(n, 0, 340282366920938463463374607431768211455))
}

theorem limits_uint128() {
    ensures int_range::lo_uint128() <= int_range::hi_uint128() by {
        reveal(int_range::lo_uint128());
        reveal(int_range::hi_uint128());
        close();
    }
}

theorem read_uint128(n: Integer) {
    ensures to_integer(int_range::clamp_uint128(n)) == int_range::clip(n, int_range::lo_uint128(), int_range::hi_uint128()) by {
        reveal(int_range::lo_uint128());
        reveal(int_range::hi_uint128());
        rewrite(int_range::lo_uint128(), (0 : Integer));
        rewrite(int_range::hi_uint128(), (340282366920938463463374607431768211455 : Integer));
        apply(int_range::clip_range(n, 0, 340282366920938463463374607431768211455));
        have to_integer(to_uint128(int_range::clip(n, 0, 340282366920938463463374607431768211455))) == int_range::clip(n, 0, 340282366920938463463374607431768211455);
        reveal(int_range::clamp_uint128(n));
        close();
    }
}

theorem rebuild_uint128(x: uint128) {
    ensures int_range::clamp_uint128(to_integer(x)) == x by {
        reveal(int_range::lo_uint128());
        reveal(int_range::hi_uint128());
        have int_range::lo_uint128() <= to_integer(x);
        have to_integer(x) <= int_range::hi_uint128();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_uint128(), int_range::hi_uint128()));
        apply(int_range::read_uint128(to_integer(x)));
        have to_integer(int_range::clamp_uint128(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<uint128> {
    function lo = int_range::lo_uint128;
    function hi = int_range::hi_uint128;
    function value = to_integer;
    function clamp = int_range::clamp_uint128;
    law limits = int_range::limits_uint128;
    law read = int_range::read_uint128;
    law rebuild = int_range::rebuild_uint128;
}

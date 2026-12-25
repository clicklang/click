import click::int_range;
import click::integer;

// A signed literal in every native format has its mathematical reading.
theorem signed_byte<T: intn>(n: Integer) {
    requires -128 <= n;
    requires n <= 127;
    ensures IntRange::value(IntRange::clamp<T>(n)) == n by {
        apply(intn::width<T>());
        apply(int_range::half_range_minimum(intn::bits<T>()));
        apply(intn::endpoints<T>());
        apply(integer::negate_order(128, int_range::half_range(intn::bits<T>())));
        have -int_range::half_range(intn::bits<T>()) <= -128;
        have IntRange::lo<T>() <= n;
        have 127 <= IntRange::hi<T>();
        have n <= IntRange::hi<T>();
        apply(IntRange::read<T>(n));
        apply(int_range::clip_inside(n, IntRange::lo<T>(), IntRange::hi<T>()));
        close();
    }
}

// Shared arithmetic on a nonempty inclusive integer interval.
theorem observed<T: IntRange>(x: T) {
    ensures IntRange::lo<T>() <= IntRange::value(x) by {
        apply(IntRange::limits<T>());
        apply(IntRange::rebuild(x));
        apply(IntRange::read<T>(IntRange::value(x)));
        apply(int_range::clip_range(IntRange::value(x), IntRange::lo<T>(), IntRange::hi<T>()));
        close();
    }
    ensures IntRange::value(x) <= IntRange::hi<T>() by {
        apply(IntRange::limits<T>());
        apply(IntRange::rebuild<T>(x));
        apply(IntRange::read<T>(IntRange::value(x)));
        apply(int_range::clip_range(IntRange::value(x), IntRange::lo<T>(), IntRange::hi<T>()));
        close();
    }
}

// Use the least nonnegative remainder even for a negative dividend.
// Both total functions return zero at a nonpositive divisor. Every
// reconstruction or cancellation theorem requires a positive divisor.
function mod_euclid(n: Integer, d: Integer) -> Integer {
    if d <= 0 { 0 } else {
        let r: Integer = truncating_remainder(n, d);
        if r < 0 { r + d } else { r }
    }
}

function div_euclid(n: Integer, d: Integer) -> Integer {
    if d <= 0 { 0 } else {
        let r: Integer = truncating_remainder(n, d);
        let q: Integer = truncating_quotient(n, d);
        if r < 0 { q - 1 } else { q }
    }
}

theorem mod_range(n: Integer, d: Integer) {
    requires d > 0;
    ensures 0 <= range::mod_euclid(n, d) and range::mod_euclid(n, d) < d by {
        have d != 0;
        have not (d <= 0);
        apply(integer::positive_divisor_remainder_lower(n, d));
        apply(integer::positive_divisor_remainder_upper(n, d));
        reveal(range::mod_euclid(n, d));
        if truncating_remainder(n, d) < 0 {
            have range::mod_euclid(n, d) == truncating_remainder(n, d) + d;
            have 0 <= truncating_remainder(n, d) + d;
            have truncating_remainder(n, d) + d < d;
            rewrite(range::mod_euclid(n, d), truncating_remainder(n, d) + d);
            close();
        } else {
            have range::mod_euclid(n, d) == truncating_remainder(n, d);
            have 0 <= truncating_remainder(n, d);
            have truncating_remainder(n, d) < d;
            rewrite(range::mod_euclid(n, d), truncating_remainder(n, d));
            close();
        }
    }
}

theorem div_reconstruct(n: Integer, d: Integer) {
    requires d > 0;
    ensures n == range::div_euclid(n, d) * d + range::mod_euclid(n, d) by {
        have d != 0;
        have not (d <= 0);
        apply(integer::truncation_identity(n, d));
        reveal(range::div_euclid(n, d));
        reveal(range::mod_euclid(n, d));
        if truncating_remainder(n, d) < 0 {
            have range::div_euclid(n, d) == truncating_quotient(n, d) - 1;
            have range::mod_euclid(n, d) == truncating_remainder(n, d) + d;
            have range::div_euclid(n, d) + 1 == truncating_quotient(n, d);
            apply(integer::multiply_add(range::div_euclid(n, d), 1, d));
            have 1 * d == d;
            have truncating_quotient(n, d) * d == range::div_euclid(n, d) * d + d;
            close();
        } else {
            have range::div_euclid(n, d) == truncating_quotient(n, d);
            have range::mod_euclid(n, d) == truncating_remainder(n, d);
            close();
        }
    }
}

// The first reduction may cross either endpoint many times. Its quotient
// cancels the second quotient because the original x already lies in [0,d).
theorem residue_cancel(x: Integer, y: Integer, d: Integer) {
    let a: Integer = x + y;
    let b: Integer = range::mod_euclid(a, d) - y;
    let q: Integer = range::div_euclid(a, d);
    let t: Integer = range::div_euclid(b, d);
    let r: Integer = range::mod_euclid(b, d);
    requires 0 <= x;
    requires x < d;
    ensures r == x by {
        have 0 < d;
        have 1 <= d;
        have d != 0;
        apply(range::mod_range(b, d));
        have 0 <= r;
        have r <= d - 1;
        apply(range::div_reconstruct(a, d));
        apply(range::div_reconstruct(b, d));
        have a == q * d + range::mod_euclid(a, d);
        have b == t * d + r;
        have x == q * d + b;
        have x == q * d + (t * d + r);
        apply(integer::multiply_add(q, t, d));
        have x == (q + t) * d + r;
        apply(integer::nonnegative_remainder_from_reconstruction(x, d, q + t, r));
        have x <= d - 1;
        have 0 * d == 0;
        have x == 0 * d + x;
        apply(integer::nonnegative_remainder_from_reconstruction(x, d, 0, x));
        close();
    }
}

theorem shift_range(l: Integer, h: Integer, n: Integer) {
    let d: Integer = h - l + 1;
    requires l <= h;
    ensures l <= l + range::mod_euclid(n, d) and l + range::mod_euclid(n, d) <= h by {
        have 0 < d;
        apply(range::mod_range(n, d));
        have 0 <= range::mod_euclid(n, d);
        have range::mod_euclid(n, d) < d;
        have l <= l + range::mod_euclid(n, d);
        have l + range::mod_euclid(n, d) <= h;
        close();
    }
}

theorem shift_cancel(x: Integer, y: Integer, l: Integer, h: Integer) {
    let d: Integer = h - l + 1;
    let a: Integer = x - l + y;
    let v: Integer = l + range::mod_euclid(a, d);
    requires l <= x;
    requires x <= h;
    ensures l + range::mod_euclid(v - l + (-y), d) == x by {
        have 0 <= x - l;
        have x - l < d;
        apply(range::residue_cancel(x - l, y, d));
        have v - l + (-y) == range::mod_euclid(a, d) - y;
        rewrite(v - l + (-y), range::mod_euclid(a, d) - y);
        have range::mod_euclid(range::mod_euclid(a, d) - y, d) == x - l;
        close();
    }
}

theorem exact_clamp<T: IntRange>(n: Integer) {
    let l: Integer = IntRange::lo<T>();
    let h: Integer = IntRange::hi<T>();
    requires l <= n;
    requires n <= h;
    ensures IntRange::value(IntRange::clamp<T>(n)) == n by {
        apply(IntRange::read<T>(n));
        apply(int_range::clip_inside(n, l, h));
        close();
    }
}

theorem injective<T: IntRange>(x: T, y: T) {
    requires IntRange::value(x) == IntRange::value(y);
    ensures x == y by {
        apply(IntRange::rebuild(x));
        apply(IntRange::rebuild(y));
        close();
    }
}

function checked_add<T: IntRange>(x: T, y: T) -> Option<T> {
    let s: Integer = IntRange::value(x) + IntRange::value(y);
    if s < IntRange::lo<T>() { Option<T>::None } else {
        if s > IntRange::hi<T>() { Option<T>::None } else {
            Option<T>::Some(IntRange::clamp<T>(s))
        }
    }
}

function saturating_add<T: IntRange>(x: T, y: T) -> T {
    IntRange::clamp<T>(IntRange::value(x) + IntRange::value(y))
}

theorem exact_add<T: IntRange>(x: T, y: T) {
    let s: Integer = IntRange::value(x) + IntRange::value(y);
    requires IntRange::lo<T>() <= s;
    requires s <= IntRange::hi<T>();
    ensures range::checked_add(x, y) == Option<T>::Some(range::saturating_add(x, y)) by {
        reveal(range::checked_add(x, y));
        reveal(range::saturating_add(x, y));
        have not (s < IntRange::lo<T>());
        have not (s > IntRange::hi<T>());
        have (if s > IntRange::hi<T>() { Option<T>::None } else {
            Option<T>::Some(IntRange::clamp<T>(s))
        }) == Option<T>::Some(IntRange::clamp<T>(s));
        have range::checked_add(x, y) == Option<T>::Some(IntRange::clamp<T>(s));
        have range::saturating_add(x, y) == IntRange::clamp<T>(s);
        close();
    }
    ensures IntRange::value(range::saturating_add(x, y)) == s by {
        reveal(range::saturating_add(x, y));
        apply(range::exact_clamp<T>(s));
        close();
    }
}

theorem saturating_read<T: IntRange>(x: T, y: T) {
    let s: Integer = IntRange::value(x) + IntRange::value(y);
    ensures IntRange::value(range::saturating_add(x, y)) == int_range::clip(s, IntRange::lo<T>(), IntRange::hi<T>()) by {
        reveal(range::saturating_add(x, y));
        apply(IntRange::read<T>(s));
        close();
    }
}

theorem outside<T: IntRange>(x: T, y: T) {
    let s: Integer = IntRange::value(x) + IntRange::value(y);
    requires s < IntRange::lo<T>() or IntRange::hi<T>() < s;
    ensures range::checked_add(x, y) == Option<T>::None by {
        reveal(range::checked_add(x, y));
        if s < IntRange::lo<T>() {
            close();
        } else {
            have s > IntRange::hi<T>();
            have (if s > IntRange::hi<T>() { Option<T>::None } else {
                Option<T>::Some(IntRange::clamp<T>(s))
            }) == Option<T>::None;
            close();
        }
    }
}

function rotate<T: IntRange>(x: T, delta: Integer) -> T {
    let l: Integer = IntRange::lo<T>();
    let d: Integer = IntRange::hi<T>() - l + 1;
    IntRange::clamp<T>(l + range::mod_euclid(IntRange::value(x) - l + delta, d))
}

function wrapping_add<T: IntRange>(x: T, y: T) -> T {
    range::rotate(x, IntRange::value(y))
}

function wrapping_sub<T: IntRange>(x: T, y: T) -> T {
    range::rotate(x, -IntRange::value(y))
}

theorem rotate_read<T: IntRange>(x: T, delta: Integer) {
    let l: Integer = IntRange::lo<T>();
    let h: Integer = IntRange::hi<T>();
    let d: Integer = h - l + 1;
    let n: Integer = IntRange::value(x) - l + delta;
    let v: Integer = l + range::mod_euclid(n, d);
    ensures IntRange::value(range::rotate(x, delta)) == v by {
        apply(IntRange::limits<T>());
        apply(range::shift_range(l, h, n));
        have l <= v;
        have v <= h;
        apply(range::exact_clamp<T>(v));
        reveal(range::rotate(x, delta));
        close();
    }
}

theorem add_sub_cancel<T: IntRange>(x: T, y: T) {
    let a: Integer = IntRange::value(x);
    let b: Integer = IntRange::value(y);
    let l: Integer = IntRange::lo<T>();
    let h: Integer = IntRange::hi<T>();
    let d: Integer = h - l + 1;
    let v: Integer = l + range::mod_euclid(a - l + b, d);
    let z: T = range::wrapping_add(x, y);
    ensures range::wrapping_sub(z, y) == x by {
        apply(range::observed(x));
        apply(range::shift_cancel(a, b, l, h));
        reveal(range::wrapping_add(x, y));
        apply(range::rotate_read(x, b));
        have IntRange::value(z) == v;
        reveal(range::wrapping_sub(z, y));
        apply(range::rotate_read(z, -b));
        have IntRange::value(range::wrapping_sub(z, y)) == l + range::mod_euclid(v - l + (-b), d);
        have IntRange::value(range::wrapping_sub(z, y)) == a;
        apply(range::injective(range::wrapping_sub(z, y), x));
        close();
    }
}

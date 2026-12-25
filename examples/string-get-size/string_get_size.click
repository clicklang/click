// Linux `string_get_size` (lib/string_helpers.c, v7.3), unchanged, for
// both unit systems (powers of 1000 and of 1024) and every flag combination.
// The proof uses Click's default x86_64-unknown-linux-gnu kernel target.
//
// It proves the call is free of undefined behavior and that `buf` holds a
// terminated string: the result, the number of characters the format
// produces, is never negative, and the terminator follows the output when it
// fits and ends the buffer when it does not.
import click::c::string;
import click::c::stdio;
import click::c::stdarg;
import click::integer;
import click::separation;
verifying "string_get_size.c";

// The length of the fraction `tmp` holds after the `if (j)` block: empty when
// no digits of precision follow, else the point and `j` digits.
function tmp_len(j: int32) -> uint64 {
    if j == 0 { 0u64 } else { j as uint64 + 1u64 }
}

// The division bounds that hold for either divisor, 1000 or 1024. The loops
// state their bounds in Integer form, `x * 1000^k <= UINT64_MAX`, so each
// step is linear and needs no rounding.
theorem left_multiply_order(factor: Integer, a: Integer, b: Integer) {
    requires a <= b;
    requires 0 <= factor;
    ensures factor * a <= factor * b by {
        deduce(a <= b, 0 <= factor);
    }
}

theorem kilo_quotient(n: Integer, d: Integer) {
    requires d != 0;
    requires 0 <= n;
    requires 1000 <= d;
    requires d <= 1024;
    ensures truncating_quotient(n, d) * 1000 <= n
        and n < truncating_quotient(n, d) * 1024 + 1024 by {
    have 1 <= d by { deduce(1000 <= d); }
    have 0 < d by { deduce(1000 <= d); }
    have 0 * d <= n by { deduce(0 <= n); }
    apply(integer::positive_divisor_quotient_lower(n, d, 0));
    apply(integer::truncation_identity(n, d));
    apply(integer::nonnegative_dividend_remainder(n, d));
    apply(integer::positive_divisor_remainder_upper(n, d));
    apply(left_multiply_order(truncating_quotient(n, d), 1000, d));
    apply(left_multiply_order(truncating_quotient(n, d), d, 1024));
    have truncating_quotient(n, d) * 1000 <= n by { deduce(
        truncating_quotient(n, d) * 1000 <= truncating_quotient(n, d) * d,
        n == truncating_quotient(n, d) * d + truncating_remainder(n, d),
        0 <= truncating_remainder(n, d)
    ); }
    have n < truncating_quotient(n, d) * 1024 + 1024 by { deduce(
        truncating_quotient(n, d) * d <= truncating_quotient(n, d) * 1024,
        n == truncating_quotient(n, d) * d + truncating_remainder(n, d),
        truncating_remainder(n, d) <= d - 1,
        d <= 1024
    ); }
    close();
    }
}

theorem kilo_divide(x: uint64, d: uint32) {
    requires 1000u32 <= d;
    requires d <= 1024u32;
    ensures to_integer(x / d as uint64) * 1000 <= to_integer(x)
        and to_integer(x) < to_integer(x / d as uint64) * 1024 + 1024 by {
        have d as uint64 != 0u64 by { deduce(1000u32 <= d); }
        have 1000 <= to_integer(d as uint64);
        have to_integer(d as uint64) <= 1024;
        have to_integer(d as uint64) != 0;
        have 0 <= to_integer(x);
        apply(integer::uint64_divide_to_integer(x, d as uint64));
        apply(kilo_quotient(to_integer(x), to_integer(d as uint64)));
        rewrite(to_integer(x / d as uint64), truncating_quotient(to_integer(x), to_integer(d as uint64)));
        close();
    }
}

theorem padded_length_at_least_width(value: uint64, width: uint64) {
    ensures width <= stdio::padded_length(value, width) by {
        reveal(stdio::padded_length(value, width)); rewrite(stdio::padded_length(value, width), if stdio::decimal_length(value) < width { width } else { stdio::decimal_length(value) });
        if stdio::decimal_length(value) < width {
            deduce(stdio::decimal_length(value) < width);
        } else {
            have width <= stdio::decimal_length(value) by {
                deduce(not (stdio::decimal_length(value) < width));
            }
            have (if stdio::decimal_length(value) < width { width } else { stdio::decimal_length(value) }) == stdio::decimal_length(value) by {
                deduce(not (stdio::decimal_length(value) < width));
            }
            rewrite((if stdio::decimal_length(value) < width { width } else { stdio::decimal_length(value) }), stdio::decimal_length(value));
            close();
        }
    }
}

// The unsigned conversion has no sign, so the field and padded widths agree.
theorem unsigned_width(negative: Bool, v: uint64) {
    requires negative == false;
    ensures stdio::field_length(negative, v, 3u64) == stdio::padded_length(v, 3u64) by {
        have stdio::number_length(negative, v) == stdio::decimal_length(v) by {
            reveal(stdio::number_length(negative, v));
            close();
        }
        reveal(stdio::field_length(negative, v, 3u64));
        rewrite(stdio::field_length(negative, v, 3u64), if stdio::number_length(negative, v) < 3u64 { 3u64 } else { stdio::number_length(negative, v) });
        rewrite(stdio::number_length(negative, v), stdio::decimal_length(v));
        reveal(stdio::padded_length(v, 3u64));
        close();
    }
}

// Transfer the C-string facts from a source argument to the pointer and
// length that the variadic contract selects from its two lists.
tactic project_string(p: const uint8*, n: uint64, a: const uint8*, m: uint64) {
    requires p == a;
    requires n == m;
    requires n <= 3u64;
    requires forall (k: uint64) { 0u64 <= k and k < n implies p[k] != 0u8 };
    requires p[n] == 0u8;
    requires forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(n + 1u64) implies defined(p[k]) };
    ensures forall (k: uint64) { 0u64 <= k and k < m implies a[k] != 0u8 };
    ensures a[m] == 0u8;
    ensures forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(m + 1u64) implies defined(a[k]) };
} by {
    have forall (k: uint64) { 0u64 <= k and k < m implies a[k] != 0u8 } by { rewrite(a, p); rewrite(m, n); close(); }
    have a[m] == 0u8 by { rewrite(a, p); rewrite(m, n); close(); }
    have forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(m + 1u64) implies defined(a[k]) } by {
        intro() { intro() {
            have to_integer(k) < to_integer(n + 1u64) by { close(); }
            instantiate(forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(n + 1u64) implies defined(p[k]) }, k);
            have a + k == p + k by { close(); }
            close();
        } }
    }
}

// The final format is "%u%s%s%s%s". Each branch supplies four
// pointer/length pairs for the fraction, space, unit and trailing B.
function size_fields(x: uint32, frac: const uint8*, nf: uint64, sep: const uint8*, ns: uint64,
    suffix: const uint8*, nu: uint64, end: const uint8*, nb: uint64) -> List<PrintField> {
    List<PrintField>::Cons(PrintField::Unsigned(x, 0u64, 0u64),
        List<PrintField>::Cons(PrintField::String(frac, nf),
            List<PrintField>::Cons(PrintField::String(sep, ns),
                List<PrintField>::Cons(PrintField::String(suffix, nu),
                    List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil)))))
}

// Bound a list one field at a time without unfolding the tail again.
theorem prepend_field(f: PrintField, rest: List<PrintField>, n: uint64, bound: uint64) {
    requires stdio::print_length(f) <= n;
    requires stdio::output_size(rest) <= bound;
    requires bound <= 12u64;
    requires n <= 20u64;
    ensures stdio::output_size(List<PrintField>::Cons(f, rest)) <= n + bound by {
        reveal(stdio::output_size(List<PrintField>::Cons(f, rest)));
        close();
    }
}

// Parse the format once, from the last conversion back to the first.
// Even the longest unit ("UNK") takes at most three bytes. The unsigned
// part takes at most 20, so the complete output fits in an int.
tactic format_plan(x: uint32, frac: const uint8*, nf: uint64, sep: const uint8*, ns: uint64,
    suffix: const uint8*, nu: uint64, end: const uint8*, nb: uint64) {
    requires stdio::decimal_length(x as uint64) <= 20u64;
    requires nf <= 3u64;
    requires forall (k: uint64) { 0u64 <= k and k < nf implies frac[k] != 0u8 };
    requires frac[nf] == 0u8;
    requires forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(nf + 1u64) implies defined(frac[k]) };
    requires ns <= 3u64;
    requires forall (k: uint64) { 0u64 <= k and k < ns implies sep[k] != 0u8 };
    requires sep[ns] == 0u8;
    requires forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(ns + 1u64) implies defined(sep[k]) };
    requires nu <= 3u64;
    requires forall (k: uint64) { 0u64 <= k and k < nu implies suffix[k] != 0u8 };
    requires suffix[nu] == 0u8;
    requires forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(nu + 1u64) implies defined(suffix[k]) };
    requires nb <= 3u64;
    requires forall (k: uint64) { 0u64 <= k and k < nb implies end[k] != 0u8 };
    requires end[nb] == 0u8;
    requires forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(nb + 1u64) implies defined(end[k]) };
    ensures stdio::buffer_fields(string_get_size.string_literal(20), 0u64, 10, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 4, false, 0u64, 0u64) == size_fields(x, frac, nf, sep, ns, suffix, nu, end, nb);
    ensures stdio::output_size(size_fields(x, frac, nf, sep, ns, suffix, nu, end, nb)) <= 2147483647u64;
    ensures stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 0) == frac;
    ensures stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 0) == nf;
    ensures forall (k: uint64) { 0u64 <= k and k < stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 0) implies stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 0)[k] != 0u8 };
    ensures stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 0)[stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 0)] == 0u8;
    ensures forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 0) + 1u64) implies defined(stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 0)[k]) };
    ensures stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 1) == sep;
    ensures stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 1) == ns;
    ensures forall (k: uint64) { 0u64 <= k and k < stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 1) implies stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 1)[k] != 0u8 };
    ensures stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 1)[stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 1)] == 0u8;
    ensures forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 1) + 1u64) implies defined(stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 1)[k]) };
    ensures stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 2) == suffix;
    ensures stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 2) == nu;
    ensures forall (k: uint64) { 0u64 <= k and k < stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 2) implies stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 2)[k] != 0u8 };
    ensures stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 2)[stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 2)] == 0u8;
    ensures forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 2) + 1u64) implies defined(stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 2)[k]) };
    ensures stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 3) == end;
    ensures stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 3) == nb;
    ensures forall (k: uint64) { 0u64 <= k and k < stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 3) implies stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 3)[k] != 0u8 };
    ensures stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 3)[stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 3)] == 0u8;
    ensures forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 3) + 1u64) implies defined(stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 3)[k]) };
} by {
    have stdio::buffer_fields(string_get_size.string_literal(20), 10u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by {
        reveal(stdio::buffer_fields(string_get_size.string_literal(20), 10u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64));
        close();
    }
    have stdio::buffer_fields(string_get_size.string_literal(20), 9u64, 1, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil), List<uint64>::Cons(nb, List<uint64>::Nil), 1, true, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil) by {
        reveal(stdio::buffer_fields(string_get_size.string_literal(20), 9u64, 1, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil), List<uint64>::Cons(nb, List<uint64>::Nil), 1, true, 0u64, 0u64));
        close();
    }
    have stdio::buffer_fields(string_get_size.string_literal(20), 8u64, 2, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil), List<uint64>::Cons(nb, List<uint64>::Nil), 1, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil) by {
        reveal(stdio::buffer_fields(string_get_size.string_literal(20), 8u64, 2, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil), List<uint64>::Cons(nb, List<uint64>::Nil), 1, false, 0u64, 0u64));
        close();
    }
    have stdio::buffer_fields(string_get_size.string_literal(20), 7u64, 3, List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil)), List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)), 2, true, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(suffix, nu), List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil)) by {
        reveal(stdio::buffer_fields(string_get_size.string_literal(20), 7u64, 3, List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil)), List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)), 2, true, 0u64, 0u64));
        close();
    }
    have stdio::buffer_fields(string_get_size.string_literal(20), 6u64, 4, List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil)), List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)), 2, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(suffix, nu), List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil)) by {
        reveal(stdio::buffer_fields(string_get_size.string_literal(20), 6u64, 4, List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil)), List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)), 2, false, 0u64, 0u64));
        close();
    }
    have stdio::buffer_fields(string_get_size.string_literal(20), 5u64, 5, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))), List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil))), 3, true, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(sep, ns), List<PrintField>::Cons(PrintField::String(suffix, nu), List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil))) by {
        reveal(stdio::buffer_fields(string_get_size.string_literal(20), 5u64, 5, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))), List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil))), 3, true, 0u64, 0u64));
        close();
    }
    have stdio::buffer_fields(string_get_size.string_literal(20), 4u64, 6, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))), List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil))), 3, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(sep, ns), List<PrintField>::Cons(PrintField::String(suffix, nu), List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil))) by {
        reveal(stdio::buffer_fields(string_get_size.string_literal(20), 4u64, 6, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))), List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil))), 3, false, 0u64, 0u64));
        close();
    }
    have stdio::buffer_fields(string_get_size.string_literal(20), 3u64, 7, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil)))), List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 4, true, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(frac, nf), List<PrintField>::Cons(PrintField::String(sep, ns), List<PrintField>::Cons(PrintField::String(suffix, nu), List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil)))) by {
        reveal(stdio::buffer_fields(string_get_size.string_literal(20), 3u64, 7, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil)))), List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 4, true, 0u64, 0u64));
        close();
    }
    have stdio::buffer_fields(string_get_size.string_literal(20), 2u64, 8, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil)))), List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 4, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(frac, nf), List<PrintField>::Cons(PrintField::String(sep, ns), List<PrintField>::Cons(PrintField::String(suffix, nu), List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil)))) by {
        reveal(stdio::buffer_fields(string_get_size.string_literal(20), 2u64, 8, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil)))), List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 4, false, 0u64, 0u64));
        close();
    }
    have stdarg::payload_matches(VarArg::Arg(CArgType::UInt, pack(x))) by close();
    have stdio::format_accepts(string_get_size.string_literal(20), 1u64, 1, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Nil), FormatState::Directive(0u64, 0u64, 0u64)) by {
        reveal(stdio::format_accepts(string_get_size.string_literal(20), 1u64, 1, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Nil), FormatState::Directive(0u64, 0u64, 0u64)));
        close();
    }
    have stdio::conversion(string_get_size.string_literal(20), 1u64, 0u64, VarArg::Arg(CArgType::UInt, pack(x)), 0u64, 0u64)
        == PrintField::Unsigned(x, 0u64, 0u64) by {
        reveal(stdio::conversion(string_get_size.string_literal(20), 1u64, 0u64, VarArg::Arg(CArgType::UInt, pack(x)), 0u64, 0u64));
        close();
    }
    have stdio::buffer_fields(string_get_size.string_literal(20), 1u64, 9, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 4, true, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Unsigned(x, 0u64, 0u64), List<PrintField>::Cons(PrintField::String(frac, nf), List<PrintField>::Cons(PrintField::String(sep, ns), List<PrintField>::Cons(PrintField::String(suffix, nu), List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil))))) by {
        reveal(stdio::buffer_fields(string_get_size.string_literal(20), 1u64, 9, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 4, true, 0u64, 0u64));
        close();
    }
    have stdio::buffer_fields(string_get_size.string_literal(20), 0u64, 10, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 4, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Unsigned(x, 0u64, 0u64), List<PrintField>::Cons(PrintField::String(frac, nf), List<PrintField>::Cons(PrintField::String(sep, ns), List<PrintField>::Cons(PrintField::String(suffix, nu), List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil))))) by {
        reveal(stdio::buffer_fields(string_get_size.string_literal(20), 0u64, 10, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 4, false, 0u64, 0u64));
        close();
    }
    have stdio::print_length(PrintField::Unsigned(x, 0u64, 0u64)) == stdio::decimal_length(x as uint64) by { close(); }
    have stdio::output_size(List<PrintField>::Nil) <= 0u64 by { reveal(stdio::output_size(List<PrintField>::Nil)); close(); }
    have stdio::print_length(PrintField::String(end, nb)) == nb by { close(); }
    apply(prepend_field(PrintField::String(end, nb), List<PrintField>::Nil, 3u64, 0u64));
    have stdio::print_length(PrintField::String(suffix, nu)) == nu by { close(); }
    apply(prepend_field(PrintField::String(suffix, nu), List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil), 3u64, 3u64));
    have stdio::print_length(PrintField::String(sep, ns)) == ns by { close(); }
    apply(prepend_field(PrintField::String(sep, ns), List<PrintField>::Cons(PrintField::String(suffix, nu), List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil)), 3u64, 6u64));
    have stdio::print_length(PrintField::String(frac, nf)) == nf by { close(); }
    apply(prepend_field(PrintField::String(frac, nf), List<PrintField>::Cons(PrintField::String(sep, ns), List<PrintField>::Cons(PrintField::String(suffix, nu), List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil))), 3u64, 9u64));
    apply(prepend_field(PrintField::Unsigned(x, 0u64, 0u64), List<PrintField>::Cons(PrintField::String(frac, nf), List<PrintField>::Cons(PrintField::String(sep, ns), List<PrintField>::Cons(PrintField::String(suffix, nu), List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil)))), 20u64, 12u64));
    have size_fields(x, frac, nf, sep, ns, suffix, nu, end, nb) == List<PrintField>::Cons(PrintField::Unsigned(x, 0u64, 0u64), List<PrintField>::Cons(PrintField::String(frac, nf), List<PrintField>::Cons(PrintField::String(sep, ns), List<PrintField>::Cons(PrintField::String(suffix, nu), List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil))))) by {
        reveal(size_fields(x, frac, nf, sep, ns, suffix, nu, end, nb));
        close();
    }
    have stdio::buffer_fields(string_get_size.string_literal(20), 0u64, 10, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 4, false, 0u64, 0u64) == size_fields(x, frac, nf, sep, ns, suffix, nu, end, nb) by {
        rewrite(size_fields(x, frac, nf, sep, ns, suffix, nu, end, nb), List<PrintField>::Cons(PrintField::Unsigned(x, 0u64, 0u64), List<PrintField>::Cons(PrintField::String(frac, nf), List<PrintField>::Cons(PrintField::String(sep, ns), List<PrintField>::Cons(PrintField::String(suffix, nu), List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil))))));
        close();
    }
    have stdio::output_size(size_fields(x, frac, nf, sep, ns, suffix, nu, end, nb)) <= 2147483647u64 by {
        rewrite(size_fields(x, frac, nf, sep, ns, suffix, nu, end, nb), List<PrintField>::Cons(PrintField::Unsigned(x, 0u64, 0u64), List<PrintField>::Cons(PrintField::String(frac, nf), List<PrintField>::Cons(PrintField::String(sep, ns), List<PrintField>::Cons(PrintField::String(suffix, nu), List<PrintField>::Cons(PrintField::String(end, nb), List<PrintField>::Nil))))));
        close();
    }
    have stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 0) == frac by { close(); }
    have stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 0) == nf by { close(); }
    project_string(frac, nf, stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 0), stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 0));
    have stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 1) == sep by { close(); }
    have stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 1) == ns by { close(); }
    project_string(sep, ns, stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 1), stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 1));
    have stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 2) == suffix by { close(); }
    have stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 2) == nu by { close(); }
    project_string(suffix, nu, stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 2), stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 2));
    have stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 3) == end by { close(); }
    have stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 3) == nb by { close(); }
    project_string(end, nb, stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(frac)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(sep)), List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(suffix)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(end)), List<VarArg>::Nil))))), 3), stdio::string_size(List<uint64>::Cons(nf, List<uint64>::Cons(ns, List<uint64>::Cons(nu, List<uint64>::Cons(nb, List<uint64>::Nil)))), 3));
}

// Only the leading dot and the first two digits of ".%03u" can survive
// the store to tmp[j + 1]. Name those bytes before stepping the call.
tactic fraction_plan(remainder: uint32) {
    ensures stdio::padded_length(remainder as uint64, 3u64) <= 20u64;
    ensures stdio::output_size(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil))) == 1u64 + stdio::padded_length(remainder as uint64, 3u64);
    ensures stdio::output_byte(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil)), 0u64) == PrintByte::Rendered(46u8);
    ensures stdio::output_byte(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil)), 1u64) == PrintByte::Rendered(stdio::padded_digit(remainder as uint64, 3u64, 48u8, 0u64));
    ensures stdio::output_byte(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil)), 2u64) == PrintByte::Rendered(stdio::padded_digit(remainder as uint64, 3u64, 48u8, 1u64));
} by {
    have stdio::decimal_length(remainder as uint64) <= 20u64 by { reveal(stdio::decimal_length(remainder as uint64)); close(); }
    have stdio::padded_length(remainder as uint64, 3u64) <= 20u64 by { reveal(stdio::padded_length(remainder as uint64, 3u64)); close(); }
    apply(unsigned_width(false, remainder as uint64));
    have stdio::print_length(PrintField::Unsigned(remainder, 3u64, 1u64)) == stdio::padded_length(remainder as uint64, 3u64) by { close(); }
    have stdio::output_size(List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil)) == stdio::padded_length(remainder as uint64, 3u64) by { close(); }
    have stdio::output_size(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil))) == 1u64 + stdio::padded_length(remainder as uint64, 3u64) by {
        reveal(stdio::output_size(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil))));
        close();
    }
    apply(padded_length_at_least_width(remainder as uint64, 3u64));
    have stdio::print_length(PrintField::Byte(46u8)) == 1u64 by { close(); }
    have 0u64 < stdio::print_length(PrintField::Unsigned(remainder, 3u64, 1u64)) by { close(); }
    have stdio::field_char(false, remainder as uint64, 3u64, 1u64, 0u64) == stdio::padded_digit(remainder as uint64, 3u64, 48u8, 0u64) by { close(); }
    have stdio::output_byte(List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil), 0u64) == PrintByte::Rendered(stdio::padded_digit(remainder as uint64, 3u64, 48u8, 0u64)) by {
        reveal(stdio::output_byte(List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil), 0u64));
        close();
    }
    have 1u64 < stdio::print_length(PrintField::Unsigned(remainder, 3u64, 1u64)) by { close(); }
    have stdio::field_char(false, remainder as uint64, 3u64, 1u64, 1u64) == stdio::padded_digit(remainder as uint64, 3u64, 48u8, 1u64) by { close(); }
    have stdio::output_byte(List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil), 1u64) == PrintByte::Rendered(stdio::padded_digit(remainder as uint64, 3u64, 48u8, 1u64)) by {
        reveal(stdio::output_byte(List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil), 1u64));
        close();
    }
    have stdio::output_byte(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil)), 0u64) == PrintByte::Rendered(46u8) by {
        reveal(stdio::output_byte(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil)), 0u64));
        close();
    }
    have stdio::output_byte(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil)), 1u64) == PrintByte::Rendered(stdio::padded_digit(remainder as uint64, 3u64, 48u8, 0u64)) by {
        reveal(stdio::output_byte(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil)), 1u64));
        close();
    }
    have stdio::output_byte(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil)), 2u64) == PrintByte::Rendered(stdio::padded_digit(remainder as uint64, 3u64, 48u8, 1u64)) by {
        reveal(stdio::output_byte(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil)), 2u64));
        close();
    }
}

int32 string_get_size(uint64 size, uint64 blk_size, uint32 units, char buf[], int32 len) {
    requires 9 <= len;
    owns buf[0..len as uint64];
    ensures 0 <= result;
    ensures result as uint64 < len as uint64 implies buf[result as uint64] == 0u8;
    ensures result as uint64 >= len as uint64 implies buf[len as uint64 - 1u64] == 0u8;
} by {
    have len as uint64 <= 2147483647u64 by { close(); }
    // Both early exits print zero. Join after blk_size == 0 sets size
    // to zero so that they share the empty-fraction proof below.
    step_until(statement(11).entry);
    branch ensuring {
        fact size != 0u64 implies blk_size != 0u64;
    } {
        true => {
            step();
            have size != 0u64 implies blk_size != 0u64 by { close(); }
        }
        false => { have size != 0u64 implies blk_size != 0u64 by { close(); } }
    }
    if size == 0u64 {
        step_until(region(77).entry);
        have stdio::decimal_length(size as uint32 as uint64) <= 20u64 by { reveal(stdio::decimal_length(size as uint32 as uint64)); close(); }
        have len as uint64 != 0u64;
        have forall (k: uint64) { 0u64 <= k and k < 0u64 implies tmp[k] != 0u8 } by {
            intro() {
                intro() {
                    have false by { deduce(k < 0u64); }
                    close();
                }
            }
        }
        have forall (k: uint64) { 0u64 <= k and k < 0u64 + 1u64 implies defined(tmp[k]) } by { enumerate(); }
        if (units & 1u32) == 1u32 {
            step();
            if (units & 1073741824u32) != 0u32 {
                if (units & 2147483648u32) != 0u32 {
                    format_plan(size as uint32, tmp as (const uint8*), 0u64, string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(9) as (const uint8*), 0u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                    step(snprintf, {
                        count: 4,
                        lengths: List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                        fields: size_fields(size as uint32, tmp as (const uint8*), 0u64, string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(9) as (const uint8*), 0u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                    });
                    step_until(function.exit);
                    close();
                } else {
                    format_plan(size as uint32, tmp as (const uint8*), 0u64, string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(9) as (const uint8*), 0u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                    step(snprintf, {
                        count: 4,
                        lengths: List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                        fields: size_fields(size as uint32, tmp as (const uint8*), 0u64, string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(9) as (const uint8*), 0u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                    });
                    step_until(function.exit);
                    close();
                }
            } else {
                if (units & 2147483648u32) != 0u32 {
                    format_plan(size as uint32, tmp as (const uint8*), 0u64, string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(9) as (const uint8*), 0u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                    step(snprintf, {
                        count: 4,
                        lengths: List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                        fields: size_fields(size as uint32, tmp as (const uint8*), 0u64, string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(9) as (const uint8*), 0u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                    });
                    step_until(function.exit);
                    close();
                } else {
                    format_plan(size as uint32, tmp as (const uint8*), 0u64, string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(9) as (const uint8*), 0u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                    step(snprintf, {
                        count: 4,
                        lengths: List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                        fields: size_fields(size as uint32, tmp as (const uint8*), 0u64, string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(9) as (const uint8*), 0u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                    });
                    step_until(function.exit);
                    close();
                }
            }
        } else {
            step();
            if (units & 1073741824u32) != 0u32 {
                if (units & 2147483648u32) != 0u32 {
                    format_plan(size as uint32, tmp as (const uint8*), 0u64, string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(0) as (const uint8*), 0u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                    step(snprintf, {
                        count: 4,
                        lengths: List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                        fields: size_fields(size as uint32, tmp as (const uint8*), 0u64, string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(0) as (const uint8*), 0u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                    });
                    step_until(function.exit);
                    close();
                } else {
                    format_plan(size as uint32, tmp as (const uint8*), 0u64, string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(0) as (const uint8*), 0u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                    step(snprintf, {
                        count: 4,
                        lengths: List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                        fields: size_fields(size as uint32, tmp as (const uint8*), 0u64, string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(0) as (const uint8*), 0u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                    });
                    step_until(function.exit);
                    close();
                }
            } else {
                if (units & 2147483648u32) != 0u32 {
                    format_plan(size as uint32, tmp as (const uint8*), 0u64, string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(0) as (const uint8*), 0u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                    step(snprintf, {
                        count: 4,
                        lengths: List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                        fields: size_fields(size as uint32, tmp as (const uint8*), 0u64, string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(0) as (const uint8*), 0u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                    });
                    step_until(function.exit);
                    close();
                } else {
                    format_plan(size as uint32, tmp as (const uint8*), 0u64, string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(0) as (const uint8*), 0u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                    step(snprintf, {
                        count: 4,
                        lengths: List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                        fields: size_fields(size as uint32, tmp as (const uint8*), 0u64, string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(0) as (const uint8*), 0u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                    });
                    step_until(function.exit);
                    close();
                }
            }
        }
    } else {
// Napier's reduction: each loop divides by `divisor[units_base]`, read once
// per iteration through a join that keeps only `1000 <= __base <= 1024`.
        step_until(loop(0).entry);
        loop {
            decreases blk_size;
            invariant 1u64 <= blk_size;
            invariant 0 <= i and i <= 4;
            invariant i == 1 implies to_integer(blk_size) * 1000 <= 18446744073709551615;
            invariant i == 2 implies to_integer(blk_size) * 1000000 <= 18446744073709551615;
            invariant i == 3 implies to_integer(blk_size) * 1000000000 <= 18446744073709551615;
            invariant i == 4 implies to_integer(blk_size) * 1000000000000 <= 18446744073709551615;
            initialize by close();
            maintain by {
                step();
                step();
                if (units & 1u32) == 1u32 ensuring {
                    fact 1000u32 <= __base;
                    fact __base <= 1024u32;
                } then {
                    step();
                } else {
                    step();
                }
                have __base as uint64 != 0u64 by { deduce(1000u32 <= __base); }
                apply(kilo_divide(at(region(23).entry, blk_size), at(region(26).entry, __base)));
                step_until(loop.back_edge);
                have 4294967296 <= to_integer(at(region(23).entry, blk_size));
                have 1u64 <= blk_size;
                have blk_size < at(region(23).entry, blk_size);
                have at(region(23).entry, i) < 4 by {
                    if at(region(23).entry, i) < 4 {
                        close();
                    } else {
                        have at(region(23).entry, i) == 4;
                        have to_integer(at(region(23).entry, blk_size)) * 1000000000000 <= 18446744073709551615 by { close(); }
                        have false by { deduce(
                            to_integer(at(region(23).entry, blk_size)) * 1000000000000 <= 18446744073709551615,
                            4294967296 <= to_integer(at(region(23).entry, blk_size))
                        ); }
                        close();
                    }
                }
                have i == 1 implies to_integer(blk_size) * 1000 <= 18446744073709551615;
                have i == 2 implies to_integer(blk_size) * 1000000 <= 18446744073709551615 by {
                    intro() {
                        have at(region(23).entry, i) == 1;
                        have to_integer(at(region(23).entry, blk_size)) * 1000 <= 18446744073709551615 by { close(); }
                        have to_integer(blk_size) * 1000000 <= 18446744073709551615 by { deduce(
                            to_integer(at(region(23).entry, blk_size) / at(region(26).entry, __base) as uint64) * 1000 <= to_integer(at(region(23).entry, blk_size)),
                            to_integer(at(region(23).entry, blk_size)) * 1000 <= 18446744073709551615
                        ); }
                        close();
                    }
                }
                have i == 3 implies to_integer(blk_size) * 1000000000 <= 18446744073709551615 by {
                    intro() {
                        have at(region(23).entry, i) == 2;
                        have to_integer(at(region(23).entry, blk_size)) * 1000000 <= 18446744073709551615 by { close(); }
                        have to_integer(blk_size) * 1000000000 <= 18446744073709551615 by { deduce(
                            to_integer(at(region(23).entry, blk_size) / at(region(26).entry, __base) as uint64) * 1000 <= to_integer(at(region(23).entry, blk_size)),
                            to_integer(at(region(23).entry, blk_size)) * 1000000 <= 18446744073709551615
                        ); }
                        close();
                    }
                }
                have i == 4 implies to_integer(blk_size) * 1000000000000 <= 18446744073709551615 by {
                    intro() {
                        have at(region(23).entry, i) == 3;
                        have to_integer(at(region(23).entry, blk_size)) * 1000000000 <= 18446744073709551615 by { close(); }
                        have to_integer(blk_size) * 1000000000000 <= 18446744073709551615 by { deduce(
                            to_integer(at(region(23).entry, blk_size) / at(region(26).entry, __base) as uint64) * 1000 <= to_integer(at(region(23).entry, blk_size)),
                            to_integer(at(region(23).entry, blk_size)) * 1000000000 <= 18446744073709551615
                        ); }
                        close();
                    }
                }
            }
        }
        step_until(loop(1).entry);
        have blk_size < 4294967296u64;
        loop {
            decreases size;
            invariant 1u64 <= size;
            invariant at(loop(1).entry, i) <= i and i <= at(loop(1).entry, i) + 4;
            invariant 0 <= at(loop(1).entry, i) and at(loop(1).entry, i) <= 4;
            invariant 1u64 <= blk_size and blk_size < 4294967296u64;
            invariant i == at(loop(1).entry, i) + 1 implies to_integer(size) * 1000 <= 18446744073709551615;
            invariant i == at(loop(1).entry, i) + 2 implies to_integer(size) * 1000000 <= 18446744073709551615;
            invariant i == at(loop(1).entry, i) + 3 implies to_integer(size) * 1000000000 <= 18446744073709551615;
            invariant i == at(loop(1).entry, i) + 4 implies to_integer(size) * 1000000000000 <= 18446744073709551615;
            initialize by close();
            maintain by {
                have i <= 8;
                apply(integer::int32_add_defined_of_nonneg_of_le_max_sub(i, 1));
                apply(integer::int32_add_to_integer(i, 1));
                step();
                step();
                if (units & 1u32) == 1u32 ensuring {
                    fact 1000u32 <= __base;
                    fact __base <= 1024u32;
                } then {
                    step();
                } else {
                    step();
                }
                have __base as uint64 != 0u64 by { deduce(1000u32 <= __base); }
                apply(kilo_divide(at(region(33).entry, size), at(region(36).entry, __base)));
                step_until(loop.back_edge);
                have 4294967296 <= to_integer(at(region(33).entry, size));
                have 1u64 <= size;
                have size < at(region(33).entry, size);
                have at(region(33).entry, i) < at(loop(1).entry, i) + 4 by {
                    if at(region(33).entry, i) < at(loop(1).entry, i) + 4 {
                        close();
                    } else {
                        have at(region(33).entry, i) == at(loop(1).entry, i) + 4;
                        have to_integer(at(region(33).entry, size)) * 1000000000000 <= 18446744073709551615 by { close(); }
                        have false by { deduce(
                            to_integer(at(region(33).entry, size)) * 1000000000000 <= 18446744073709551615,
                            4294967296 <= to_integer(at(region(33).entry, size))
                        ); }
                        close();
                    }
                }
                have i == at(loop(1).entry, i) + 1 implies to_integer(size) * 1000 <= 18446744073709551615 by {
                    intro() {
                        deduce(to_integer(at(region(33).entry, size) / at(region(36).entry, __base) as uint64) * 1000 <= to_integer(at(region(33).entry, size)));
                    }
                }
                have i == at(loop(1).entry, i) + 2 implies to_integer(size) * 1000000 <= 18446744073709551615 by {
                    intro() {
                        have at(region(33).entry, i) == at(loop(1).entry, i) + 1 by {
                            deduce(
                                i == at(loop(1).entry, i) + 2,
                                to_integer(at(region(33).entry, i) + 1) == to_integer(at(region(33).entry, i)) + 1
                            );
                        }
                        have to_integer(at(region(33).entry, size)) * 1000 <= 18446744073709551615 by { close(); }
                        have to_integer(size) * 1000000 <= 18446744073709551615 by { deduce(
                            to_integer(at(region(33).entry, size) / at(region(36).entry, __base) as uint64) * 1000 <= to_integer(at(region(33).entry, size)),
                            to_integer(at(region(33).entry, size)) * 1000 <= 18446744073709551615
                        ); }
                        close();
                    }
                }
                have i == at(loop(1).entry, i) + 3 implies to_integer(size) * 1000000000 <= 18446744073709551615 by {
                    intro() {
                        have at(region(33).entry, i) == at(loop(1).entry, i) + 2 by {
                            deduce(
                                i == at(loop(1).entry, i) + 3,
                                to_integer(at(region(33).entry, i) + 1) == to_integer(at(region(33).entry, i)) + 1
                            );
                        }
                        have to_integer(at(region(33).entry, size)) * 1000000 <= 18446744073709551615 by { close(); }
                        have to_integer(size) * 1000000000 <= 18446744073709551615 by { deduce(
                            to_integer(at(region(33).entry, size) / at(region(36).entry, __base) as uint64) * 1000 <= to_integer(at(region(33).entry, size)),
                            to_integer(at(region(33).entry, size)) * 1000000 <= 18446744073709551615
                        ); }
                        close();
                    }
                }
                have i == at(loop(1).entry, i) + 4 implies to_integer(size) * 1000000000000 <= 18446744073709551615 by {
                    intro() {
                        have at(region(33).entry, i) == at(loop(1).entry, i) + 3 by {
                            deduce(
                                i == at(loop(1).entry, i) + 4,
                                to_integer(at(region(33).entry, i) + 1) == to_integer(at(region(33).entry, i)) + 1
                            );
                        }
                        have to_integer(at(region(33).entry, size)) * 1000000000 <= 18446744073709551615 by { close(); }
                        have to_integer(size) * 1000000000000 <= 18446744073709551615 by { deduce(
                            to_integer(at(region(33).entry, size) / at(region(36).entry, __base) as uint64) * 1000 <= to_integer(at(region(33).entry, size)),
                            to_integer(at(region(33).entry, size)) * 1000000000 <= 18446744073709551615
                        ); }
                        close();
                    }
                }
            }
        }
        have size < 4294967296u64;
        have to_integer(size) <= 4294967295;
        have to_integer(blk_size) <= 4294967295;
        have 1 <= to_integer(blk_size);
        have 1 <= to_integer(size);
        have 0 <= to_integer(blk_size);
        have 0 <= to_integer(size);
        apply(integer::multiply_order_nonnegative(to_integer(size), 4294967295, to_integer(blk_size)));
        have 4294967295 * to_integer(blk_size) <= 18446744065119617025;
        have to_integer(size) * to_integer(blk_size) <= 18446744073709551615;
        apply(integer::uint64_multiply_to_integer(size, blk_size));
        apply(integer::multiply_order_nonnegative(1, to_integer(size), to_integer(blk_size)));
        have 1 <= to_integer(size * blk_size);
        have 1u64 <= size * blk_size;
// `size *= blk_size` cannot wrap: both factors are below 2^32.
        step();
        step_until(loop(2).entry);
        loop {
            decreases size;
            invariant 1u64 <= size;
            invariant remainder <= 1023u32;
            invariant (units & 1u32) != 1u32 implies remainder <= 999u32;
            invariant at(loop(2).entry, i) <= i and i <= at(loop(2).entry, i) + 6;
            invariant 0 <= at(loop(2).entry, i) and at(loop(2).entry, i) <= 8;
            invariant i == at(loop(2).entry, i) + 1 implies to_integer(size) * 1000 <= 18446744073709551615;
            invariant i == at(loop(2).entry, i) + 2 implies to_integer(size) * 1000000 <= 18446744073709551615;
            invariant i == at(loop(2).entry, i) + 3 implies to_integer(size) * 1000000000 <= 18446744073709551615;
            invariant i == at(loop(2).entry, i) + 4 implies to_integer(size) * 1000000000000 <= 18446744073709551615;
            invariant i == at(loop(2).entry, i) + 5 implies to_integer(size) * 1000000000000000 <= 18446744073709551615;
            invariant i == at(loop(2).entry, i) + 6 implies to_integer(size) * 1000000000000000000 <= 18446744073709551615;
            initialize by close();
            maintain by {
                have i <= 14;
                apply(integer::int32_add_defined_of_nonneg_of_le_max_sub(i, 1));
                apply(integer::int32_add_to_integer(i, 1));
                if (units & 1u32) == 1u32 {
                    if 1024u64 <= size {
                        finish();
                        step_until(loop.back_edge);
                        apply(kilo_divide(at(statement(16).region(1).entry, size), 1024u32));
                        have 1024 <= to_integer(at(statement(16).region(1).entry, size));
                        have 1u64 <= size;
                        have size < at(statement(16).region(1).entry, size);
                        have to_integer(at(statement(16).region(1).entry, size) % 1024u64) <= 1023;
                        have to_integer(remainder) == to_integer(at(statement(16).region(1).entry, size) % 1024u64);
                        have remainder <= 1023u32;
                        have (units & 1u32) != 1u32 implies remainder <= 999u32;
                        have at(statement(16).region(1).entry, i) < at(loop(2).entry, i) + 6 by {
                            if at(statement(16).region(1).entry, i) < at(loop(2).entry, i) + 6 {
                                close();
                            } else {
                                have at(statement(16).region(1).entry, i) == at(loop(2).entry, i) + 6;
                                have to_integer(at(statement(16).region(1).entry, size)) * 1000000000000000000 <= 18446744073709551615 by { close(); }
                                have false by { deduce(
                                    to_integer(at(statement(16).region(1).entry, size)) * 1000000000000000000 <= 18446744073709551615,
                                    1024 <= to_integer(at(statement(16).region(1).entry, size))
                                ); }
                                close();
                            }
                        }
                        have i == at(loop(2).entry, i) + 1 implies to_integer(size) * 1000 <= 18446744073709551615 by {
                            intro() {
                                deduce(to_integer(at(statement(16).region(1).entry, size) / 1024u32 as uint64) * 1000 <= to_integer(at(statement(16).region(1).entry, size)));
                            }
                        }
                        have i == at(loop(2).entry, i) + 2 implies to_integer(size) * 1000000 <= 18446744073709551615 by {
                            intro() {
                                have at(statement(16).region(1).entry, i) == at(loop(2).entry, i) + 1;
                                have to_integer(at(statement(16).region(1).entry, size)) * 1000 <= 18446744073709551615 by { close(); }
                                have to_integer(size) * 1000000 <= 18446744073709551615 by { deduce(
                                    to_integer(at(statement(16).region(1).entry, size) / 1024u32 as uint64) * 1000 <= to_integer(at(statement(16).region(1).entry, size)),
                                    to_integer(at(statement(16).region(1).entry, size)) * 1000 <= 18446744073709551615
                                ); }
                                close();
                            }
                        }
                        have i == at(loop(2).entry, i) + 3 implies to_integer(size) * 1000000000 <= 18446744073709551615 by {
                            intro() {
                                have at(statement(16).region(1).entry, i) == at(loop(2).entry, i) + 2;
                                have to_integer(at(statement(16).region(1).entry, size)) * 1000000 <= 18446744073709551615 by { close(); }
                                have to_integer(size) * 1000000000 <= 18446744073709551615 by { deduce(
                                    to_integer(at(statement(16).region(1).entry, size) / 1024u32 as uint64) * 1000 <= to_integer(at(statement(16).region(1).entry, size)),
                                    to_integer(at(statement(16).region(1).entry, size)) * 1000000 <= 18446744073709551615
                                ); }
                                close();
                            }
                        }
                        have i == at(loop(2).entry, i) + 4 implies to_integer(size) * 1000000000000 <= 18446744073709551615 by {
                            intro() {
                                have at(statement(16).region(1).entry, i) == at(loop(2).entry, i) + 3;
                                have to_integer(at(statement(16).region(1).entry, size)) * 1000000000 <= 18446744073709551615 by { close(); }
                                have to_integer(size) * 1000000000000 <= 18446744073709551615 by { deduce(
                                    to_integer(at(statement(16).region(1).entry, size) / 1024u32 as uint64) * 1000 <= to_integer(at(statement(16).region(1).entry, size)),
                                    to_integer(at(statement(16).region(1).entry, size)) * 1000000000 <= 18446744073709551615
                                ); }
                                close();
                            }
                        }
                        have i == at(loop(2).entry, i) + 5 implies to_integer(size) * 1000000000000000 <= 18446744073709551615 by {
                            intro() {
                                have at(statement(16).region(1).entry, i) == at(loop(2).entry, i) + 4;
                                have to_integer(at(statement(16).region(1).entry, size)) * 1000000000000 <= 18446744073709551615 by { close(); }
                                have to_integer(size) * 1000000000000000 <= 18446744073709551615 by { deduce(
                                    to_integer(at(statement(16).region(1).entry, size) / 1024u32 as uint64) * 1000 <= to_integer(at(statement(16).region(1).entry, size)),
                                    to_integer(at(statement(16).region(1).entry, size)) * 1000000000000 <= 18446744073709551615
                                ); }
                                close();
                            }
                        }
                        have i == at(loop(2).entry, i) + 6 implies to_integer(size) * 1000000000000000000 <= 18446744073709551615 by {
                            intro() {
                                have at(statement(16).region(1).entry, i) == at(loop(2).entry, i) + 5;
                                have to_integer(at(statement(16).region(1).entry, size)) * 1000000000000000 <= 18446744073709551615 by { close(); }
                                have to_integer(size) * 1000000000000000000 <= 18446744073709551615 by { deduce(
                                    to_integer(at(statement(16).region(1).entry, size) / 1024u32 as uint64) * 1000 <= to_integer(at(statement(16).region(1).entry, size)),
                                    to_integer(at(statement(16).region(1).entry, size)) * 1000000000000000 <= 18446744073709551615
                                ); }
                                close();
                            }
                        }
                    } else {
                        finish();
                        step();
                        step();
                    }
                } else {
                    if 1000u64 <= size {
                        finish();
                        step_until(loop.back_edge);
                        apply(kilo_divide(at(statement(16).region(1).entry, size), 1000u32));
                        have 1000 <= to_integer(at(statement(16).region(1).entry, size));
                        have 1u64 <= size;
                        have size < at(statement(16).region(1).entry, size);
                        have to_integer(at(statement(16).region(1).entry, size) % 1000u64) <= 999;
                        have to_integer(remainder) == to_integer(at(statement(16).region(1).entry, size) % 1000u64);
                        have remainder <= 1023u32;
                        have remainder <= 999u32;
                        have (units & 1u32) != 1u32 implies remainder <= 999u32;
                        have at(statement(16).region(1).entry, i) < at(loop(2).entry, i) + 6 by {
                            if at(statement(16).region(1).entry, i) < at(loop(2).entry, i) + 6 {
                                close();
                            } else {
                                have at(statement(16).region(1).entry, i) == at(loop(2).entry, i) + 6;
                                have to_integer(at(statement(16).region(1).entry, size)) * 1000000000000000000 <= 18446744073709551615 by { close(); }
                                have false by { deduce(
                                    to_integer(at(statement(16).region(1).entry, size)) * 1000000000000000000 <= 18446744073709551615,
                                    1000 <= to_integer(at(statement(16).region(1).entry, size))
                                ); }
                                close();
                            }
                        }
                        have i == at(loop(2).entry, i) + 1 implies to_integer(size) * 1000 <= 18446744073709551615 by {
                            intro() {
                                deduce(to_integer(at(statement(16).region(1).entry, size) / 1000u32 as uint64) * 1000 <= to_integer(at(statement(16).region(1).entry, size)));
                            }
                        }
                        have i == at(loop(2).entry, i) + 2 implies to_integer(size) * 1000000 <= 18446744073709551615 by {
                            intro() {
                                have at(statement(16).region(1).entry, i) == at(loop(2).entry, i) + 1;
                                have to_integer(at(statement(16).region(1).entry, size)) * 1000 <= 18446744073709551615 by { close(); }
                                have to_integer(size) * 1000000 <= 18446744073709551615 by { deduce(
                                    to_integer(at(statement(16).region(1).entry, size) / 1000u32 as uint64) * 1000 <= to_integer(at(statement(16).region(1).entry, size)),
                                    to_integer(at(statement(16).region(1).entry, size)) * 1000 <= 18446744073709551615
                                ); }
                                close();
                            }
                        }
                        have i == at(loop(2).entry, i) + 3 implies to_integer(size) * 1000000000 <= 18446744073709551615 by {
                            intro() {
                                have at(statement(16).region(1).entry, i) == at(loop(2).entry, i) + 2;
                                have to_integer(at(statement(16).region(1).entry, size)) * 1000000 <= 18446744073709551615 by { close(); }
                                have to_integer(size) * 1000000000 <= 18446744073709551615 by { deduce(
                                    to_integer(at(statement(16).region(1).entry, size) / 1000u32 as uint64) * 1000 <= to_integer(at(statement(16).region(1).entry, size)),
                                    to_integer(at(statement(16).region(1).entry, size)) * 1000000 <= 18446744073709551615
                                ); }
                                close();
                            }
                        }
                        have i == at(loop(2).entry, i) + 4 implies to_integer(size) * 1000000000000 <= 18446744073709551615 by {
                            intro() {
                                have at(statement(16).region(1).entry, i) == at(loop(2).entry, i) + 3;
                                have to_integer(at(statement(16).region(1).entry, size)) * 1000000000 <= 18446744073709551615 by { close(); }
                                have to_integer(size) * 1000000000000 <= 18446744073709551615 by { deduce(
                                    to_integer(at(statement(16).region(1).entry, size) / 1000u32 as uint64) * 1000 <= to_integer(at(statement(16).region(1).entry, size)),
                                    to_integer(at(statement(16).region(1).entry, size)) * 1000000000 <= 18446744073709551615
                                ); }
                                close();
                            }
                        }
                        have i == at(loop(2).entry, i) + 5 implies to_integer(size) * 1000000000000000 <= 18446744073709551615 by {
                            intro() {
                                have at(statement(16).region(1).entry, i) == at(loop(2).entry, i) + 4;
                                have to_integer(at(statement(16).region(1).entry, size)) * 1000000000000 <= 18446744073709551615 by { close(); }
                                have to_integer(size) * 1000000000000000 <= 18446744073709551615 by { deduce(
                                    to_integer(at(statement(16).region(1).entry, size) / 1000u32 as uint64) * 1000 <= to_integer(at(statement(16).region(1).entry, size)),
                                    to_integer(at(statement(16).region(1).entry, size)) * 1000000000000 <= 18446744073709551615
                                ); }
                                close();
                            }
                        }
                        have i == at(loop(2).entry, i) + 6 implies to_integer(size) * 1000000000000000000 <= 18446744073709551615 by {
                            intro() {
                                have at(statement(16).region(1).entry, i) == at(loop(2).entry, i) + 5;
                                have to_integer(at(statement(16).region(1).entry, size)) * 1000000000000000 <= 18446744073709551615 by { close(); }
                                have to_integer(size) * 1000000000000000000 <= 18446744073709551615 by { deduce(
                                    to_integer(at(statement(16).region(1).entry, size) / 1000u32 as uint64) * 1000 <= to_integer(at(statement(16).region(1).entry, size)),
                                    to_integer(at(statement(16).region(1).entry, size)) * 1000000000000000 <= 18446744073709551615
                                ); }
                                close();
                            }
                        }
                    } else {
                        finish();
                        step();
                        step();
                    }
                }
            }
            otherwise {
                have size < 1024u64 by {
                    cases {
                        (units & 1u32) == 1u32 and 1024u64 > size => { close(); }
                        1000u64 > size and remainder <= 999u32 => { deduce(1000u64 > size); }
                    }
                }
            }
        }
        have not (1024u64 <= size) or not (1000u64 <= size);
        have size < 1024u64 by {
            cases {
                not (1024u64 <= size) => { deduce(not (1024u64 <= size)); }
                not (1000u64 <= size) => { deduce(not (1000u64 <= size)); }
            }
        }
// The digits of precision: `j` is 0, 1, or 2, and `sf_cap` stays below 1024.
        step_until(loop(3).entry);
        loop {
            decreases 2 - j;
            invariant 0 <= j and j <= 2;
            invariant 1u32 <= sf_cap and sf_cap <= 1023u32;
            invariant j == 1 implies 10u32 <= sf_cap;
            invariant j == 2 implies 100u32 <= sf_cap;
            initialize by close();
            maintain by {
                let head = statement(18).statement(0).entry;
                step_until(loop.back_edge);
                have to_integer(at(head, sf_cap)) * 10 <= 4294967295;
                apply(integer::uint32_mul_guard_of_integer_bound(at(head, sf_cap), 10u32));
                apply(integer::uint32_multiply_to_integer(at(head, sf_cap), 10u32));
                have at(head, sf_cap) <= 99u32;
                have 1u32 <= sf_cap;
                have sf_cap <= 1023u32;
                have 10u32 <= sf_cap;
                have at(head, j) < 2 by {
                    if at(head, j) < 2 {
                        close();
                    } else {
                        have at(head, j) == 2;
                        have 100u32 <= at(head, sf_cap) by { close(); }
                        have 99u32 < at(head, sf_cap);
                        close();
                    }
                }
                have j <= 2;
                have 0 <= 2 - j;
                have j == 2 implies 100u32 <= sf_cap by {
                    intro() {
                        have at(head, j) == 1;
                        have 10u32 <= at(head, sf_cap) by { close(); }
                        have 100u32 <= sf_cap;
                        close();
                    }
                }
            }
        }
// Binary units express the remainder in thousandths.
        branch ensuring {
            fact remainder <= 999u32;
        } {
            true => {
                have to_integer(remainder) * 1000 <= 4294967295;
                apply(integer::uint32_mul_guard_of_integer_bound(remainder, 1000u32));
                apply(integer::uint32_multiply_to_integer(remainder, 1000u32));
                have remainder * 1000u32 <= 1023000u32;
                have remainder * 1000u32 >> 10 <= 999u32 by { close(); }
                step();
                step();
                have to_integer(remainder) <= 999 by { close(); }
                apply(integer::uint32_le_of_to_integer_le(remainder, 999u32));
            }
            false => {
                have remainder <= 999u32;
            }
        }
// Rounding: `rounding[j]` is read through a join on `j`.
        if j == 0 ensuring {
            fact remainder <= 1499u32;
        } then {
            step();
            step();
            have remainder <= 1499u32;
        } else {
            if j == 1 ensuring {
                fact remainder <= 1499u32;
            } then {
                step();
                step();
                have remainder <= 1499u32;
            } else {
                have 0 <= j and j <= 2;
                have 1 <= j by { deduce(0 <= j, j != 0); }
                have 2 <= j by { deduce(1 <= j, j != 1); }
                have j == 2 by { deduce(2 <= j, j <= 2); }
                step();
                step();
                have remainder <= 1499u32;
            }
        }
// The carry keeps `remainder` a three-digit fraction and `size <= 1024`.
        branch ensuring {
            fact remainder <= 999u32;
            fact 1u64 <= size;
            fact size <= 1024u64;
        } {
            true => {
                step();
                step();
                have remainder <= 999u32;
                have 1u64 <= size;
                have size <= 1024u64;
            }
            false => {
                have remainder <= 999u32;
                have size <= 1024u64;
            }
        }
        have 0 <= j and j <= 2;
// The fraction string: `tmp` is a C string of length `tmp_len(j)` after
// the `if (j)` block, exported through its join. Its length bound comes first,
// so the quantified facts about `tmp` are also read natively.
        if j == 0 ensuring {
            fact tmp_len(j) <= 3u64;
        } then {
            have tmp_len(j) == 0u64 by { rewrite(j, 0); reveal(tmp_len(0)); close(); }
            have tmp_len(j) <= 3u64;
        } else {
            if j == 1 ensuring {
                fact tmp_len(j) <= 3u64;
            } then {
                have tmp_len(j) == 2u64 by { rewrite(j, 1); reveal(tmp_len(1)); close(); }
                have tmp_len(j) <= 3u64;
            } else {
                have 1 <= j by { deduce(0 <= j, j != 0); }
                have 2 <= j by { deduce(1 <= j, j != 1); }
                have j == 2 by { deduce(2 <= j, j <= 2); }
                have tmp_len(j) == 3u64 by { rewrite(j, 2); reveal(tmp_len(2)); close(); }
                have tmp_len(j) <= 3u64;
            }
        }
        have to_integer(tmp_len(j)) + 1 <= 18446744073709551615;
        branch ensuring {
            fact forall (k: uint64) { 0u64 <= k and k < tmp_len(j) implies (tmp as (uint8*))[k] != 0u8 };
            fact forall (k: uint64) { 0u64 <= k and k < tmp_len(j) + 1u64 implies defined((tmp as (uint8*))[k]) };
            fact (tmp as (uint8*))[tmp_len(j)] == 0u8;
        } {
            true => {
                // Literal 18 is ".%03u". The first digit in the format
                // sets the zero flag and the second sets the width.
                apply(padded_length_at_least_width(remainder as uint64, 3u64));
                have stdio::buffer_fields(string_get_size.string_literal(18), 5u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by { reveal(stdio::buffer_fields(string_get_size.string_literal(18), 5u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64)); close(); }
                have stdarg::payload_matches(VarArg::Arg(CArgType::UInt, pack(remainder))) by close();
                have stdio::format_accepts(string_get_size.string_literal(18), 4u64, 1, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(remainder)), List<VarArg>::Nil), FormatState::Directive(1u64, 0u64, 0u64)) by {
                    reveal(stdio::format_accepts(string_get_size.string_literal(18), 4u64, 1, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(remainder)), List<VarArg>::Nil), FormatState::Directive(1u64, 0u64, 0u64)));
                    close();
                }
                have stdio::conversion(string_get_size.string_literal(18), 4u64, 0u64, VarArg::Arg(CArgType::UInt, pack(remainder)), 3u64, 1u64)
                    == PrintField::Unsigned(remainder, 3u64, 1u64) by {
                    reveal(stdio::conversion(string_get_size.string_literal(18), 4u64, 0u64, VarArg::Arg(CArgType::UInt, pack(remainder)), 3u64, 1u64));
                    close();
                }
                have stdio::buffer_fields(string_get_size.string_literal(18), 4u64, 1, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(remainder)), List<VarArg>::Nil), List<uint64>::Nil, 0, true, 3u64, 1u64) == List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil) by { reveal(stdio::buffer_fields(string_get_size.string_literal(18), 4u64, 1, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(remainder)), List<VarArg>::Nil), List<uint64>::Nil, 0, true, 3u64, 1u64)); close(); }
                have stdio::buffer_fields(string_get_size.string_literal(18), 3u64, 2, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(remainder)), List<VarArg>::Nil), List<uint64>::Nil, 0, true, 0u64, 1u64) == List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil) by { reveal(stdio::buffer_fields(string_get_size.string_literal(18), 3u64, 2, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(remainder)), List<VarArg>::Nil), List<uint64>::Nil, 0, true, 0u64, 1u64)); close(); }
                have stdio::buffer_fields(string_get_size.string_literal(18), 2u64, 3, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(remainder)), List<VarArg>::Nil), List<uint64>::Nil, 0, true, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil) by { reveal(stdio::buffer_fields(string_get_size.string_literal(18), 2u64, 3, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(remainder)), List<VarArg>::Nil), List<uint64>::Nil, 0, true, 0u64, 0u64)); close(); }
                have stdio::buffer_fields(string_get_size.string_literal(18), 1u64, 4, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(remainder)), List<VarArg>::Nil), List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil) by { reveal(stdio::buffer_fields(string_get_size.string_literal(18), 1u64, 4, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(remainder)), List<VarArg>::Nil), List<uint64>::Nil, 0, false, 0u64, 0u64)); close(); }
                have stdio::buffer_fields(string_get_size.string_literal(18), 0u64, 5, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(remainder)), List<VarArg>::Nil), List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil)) by { reveal(stdio::buffer_fields(string_get_size.string_literal(18), 0u64, 5, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(remainder)), List<VarArg>::Nil), List<uint64>::Nil, 0, false, 0u64, 0u64)); close(); }
                fraction_plan(remainder);
                step(snprintf, { count: 0, lengths: List<uint64>::Nil, fields: List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil)) });
                have 0u64 < stdio::output_size(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil))) and to_integer(0u64) + 1 < 12 by { close(); }
                instantiate(forall (k: uint64) { k < stdio::output_size(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil))) and to_integer(k) + 1 < 12 implies defined(((tmp + k) as (uint8*))[0u64]) }, 0u64);
                have defined((tmp as (uint8*))[0u64]) by { close(); }
                instantiate(forall (k: uint64) { k < stdio::output_size(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil))) and to_integer(k) + 1 < 12 implies ((tmp + k) as (uint8*))[0u64] == match stdio::output_byte(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil)), k) { PrintByte::Rendered(b) => b, PrintByte::Copy(p, z) => p[z], } }, 0u64);
                have (tmp as (uint8*))[0u64] == 46u8 by { close(); }
                have (tmp as (uint8*))[0u64] != 0u8 by { close(); }
                have 1u64 < stdio::output_size(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil))) and to_integer(1u64) + 1 < 12 by { close(); }
                instantiate(forall (k: uint64) { k < stdio::output_size(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil))) and to_integer(k) + 1 < 12 implies defined(((tmp + k) as (uint8*))[0u64]) }, 1u64);
                have defined(((tmp + 1u64) as (uint8*))[0u64]) by { close(); }
                have defined((tmp as (uint8*))[1u64]) by { close(); }
                instantiate(forall (k: uint64) { k < stdio::output_size(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil))) and to_integer(k) + 1 < 12 implies ((tmp + k) as (uint8*))[0u64] == match stdio::output_byte(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil)), k) { PrintByte::Rendered(b) => b, PrintByte::Copy(p, z) => p[z], } }, 1u64);
                have ((tmp + 1u64) as (uint8*))[0u64] == stdio::padded_digit(remainder as uint64, 3u64, 48u8, 0u64) by { close(); }
                have (tmp as (uint8*))[1u64] == stdio::padded_digit(remainder as uint64, 3u64, 48u8, 0u64) by { close(); }
                apply(stdio::padded_digit_lower_bound(remainder as uint64, 3u64, 0u64));
                have (tmp as (uint8*))[1u64] != 0u8 by { close(); }
                have 2u64 < stdio::output_size(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil))) and to_integer(2u64) + 1 < 12 by { close(); }
                instantiate(forall (k: uint64) { k < stdio::output_size(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil))) and to_integer(k) + 1 < 12 implies defined(((tmp + k) as (uint8*))[0u64]) }, 2u64);
                have defined(((tmp + 2u64) as (uint8*))[0u64]) by { close(); }
                have defined((tmp as (uint8*))[2u64]) by { close(); }
                instantiate(forall (k: uint64) { k < stdio::output_size(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil))) and to_integer(k) + 1 < 12 implies ((tmp + k) as (uint8*))[0u64] == match stdio::output_byte(List<PrintField>::Cons(PrintField::Byte(46u8), List<PrintField>::Cons(PrintField::Unsigned(remainder, 3u64, 1u64), List<PrintField>::Nil)), k) { PrintByte::Rendered(b) => b, PrintByte::Copy(p, z) => p[z], } }, 2u64);
                have ((tmp + 2u64) as (uint8*))[0u64] == stdio::padded_digit(remainder as uint64, 3u64, 48u8, 1u64) by { close(); }
                have (tmp as (uint8*))[2u64] == stdio::padded_digit(remainder as uint64, 3u64, 48u8, 1u64) by { close(); }
                apply(stdio::padded_digit_lower_bound(remainder as uint64, 3u64, 1u64));
                have (tmp as (uint8*))[2u64] != 0u8 by { close(); }
                if j == 1 ensuring {
                    fact to_integer(tmp_len(j)) + 1 <= 18446744073709551615;
                    fact forall (k: uint64) { 0u64 <= k and k < tmp_len(j) implies (tmp as (uint8*))[k] != 0u8 };
                    fact forall (k: uint64) { 0u64 <= k and k < tmp_len(j) + 1u64 implies defined((tmp as (uint8*))[k]) };
                    fact (tmp as (uint8*))[tmp_len(j)] == 0u8;
                } then {
                    step();
                    // The terminator changes one cell; preserve the earlier bytes explicitly.
                    have ((j + 1) as int32) != 0 by { rewrite(j, 1); close(); }
                    have separate(memory((tmp as (uint8*))[j + 1]), memory((tmp as (uint8*))[0u64])) by {
                        apply(separation::separate_elements(tmp, (j + 1 : int32), 0));
                    }
                    have separate(statement(22).statement(1).footprint, memory((tmp as (uint8*))[0u64])) by {
                        close();
                    }
                    have (tmp as (uint8*))[0u64] == at(statement(22).statement(1).entry, (tmp as (uint8*))[0u64]) by {
                        close();
                    }
                    have (tmp as (uint8*))[0u64] != 0u8 by { close(); }
                    have defined((tmp as (uint8*))[0u64]) by {
                        close();
                    }
                    have ((j + 1) as int32) != 1 by { rewrite(j, 1); close(); }
                    have separate(memory((tmp as (uint8*))[j + 1]), memory((tmp as (uint8*))[1u64])) by {
                        apply(separation::separate_elements(tmp, (j + 1 : int32), 1));
                    }
                    have separate(statement(22).statement(1).footprint, memory((tmp as (uint8*))[1u64])) by {
                        close();
                    }
                    have (tmp as (uint8*))[1u64] == at(statement(22).statement(1).entry, (tmp as (uint8*))[1u64]) by {
                        close();
                    }
                    have (tmp as (uint8*))[1u64] != 0u8 by { close(); }
                    have defined((tmp as (uint8*))[1u64]) by {
                        close();
                    }
                    have &(tmp as (uint8*))[j + 1] == &(tmp as (uint8*))[2u64] by { rewrite(j, 1); close(); }
                    have defined((tmp as (uint8*))[2u64]) by {
                        rewrite(&(tmp as (uint8*))[2u64], &(tmp as (uint8*))[j + 1]);
                        close();
                    }
                    have (tmp as (uint8*))[2u64] == 0u8 by {
                        rewrite(&(tmp as (uint8*))[2u64], &(tmp as (uint8*))[j + 1]);
                        close();
                    }
                    have tmp_len(j) == 2u64 by { rewrite(j, 1); reveal(tmp_len(1)); close(); }
                    have (tmp as (uint8*))[tmp_len(j)] == 0u8 by { rewrite(tmp_len(j), 2u64); close(); }
                    have to_integer(tmp_len(j)) + 1 <= 18446744073709551615;
                    have forall (k: uint64) { 0u64 <= k and k < 2u64 implies (tmp as (uint8*))[k] != 0u8 } by { enumerate(); }
                    have forall (k: uint64) { 0u64 <= k and k < 3u64 implies defined((tmp as (uint8*))[k]) } by { enumerate(); }
                    have forall (k: uint64) { 0u64 <= k and k < tmp_len(j) implies (tmp as (uint8*))[k] != 0u8 } by {
                        intro() {
                            intro() {
                                have k < 2u64 by { deduce(k < tmp_len(j), tmp_len(j) == 2u64); }
                                instantiate(forall (k: uint64) { 0u64 <= k and k < 2u64 implies (tmp as (uint8*))[k] != 0u8 }, k);
                                close();
                            }
                        }
                    }
                    have forall (k: uint64) { 0u64 <= k and k < tmp_len(j) + 1u64 implies defined((tmp as (uint8*))[k]) } by {
                        intro() {
                            intro() {
                                have k < 3u64 by { deduce(k < tmp_len(j) + 1u64, tmp_len(j) == 2u64); }
                                instantiate(forall (k: uint64) { 0u64 <= k and k < 3u64 implies defined((tmp as (uint8*))[k]) }, k);
                                close();
                            }
                        }
                    }
                } else {
                    have 0 <= j and j <= 2;
                    have 1 <= j by { deduce(0 <= j, j != 0); }
                    have 2 <= j by { deduce(1 <= j, j != 1); }
                    have j == 2 by { deduce(2 <= j, j <= 2); }
                    let fmt = statement(22).statement(1).entry;
                    step();
                    have ((j + 1) as int32) != 0 by { rewrite(j, 2); close(); }
                    have separate(memory((tmp as (uint8*))[j + 1]), memory((tmp as (uint8*))[0u64])) by {
                        apply(separation::separate_elements(tmp, (j + 1 : int32), 0));
                    }
                    have separate(statement(22).statement(1).footprint, memory((tmp as (uint8*))[0u64])) by {
                        close();
                    }
                    have (tmp as (uint8*))[0u64] == at(fmt, (tmp as (uint8*))[0u64]) by {
                        close();
                    }
                    have (tmp as (uint8*))[0u64] != 0u8 by { close(); }
                    have defined((tmp as (uint8*))[0u64]) by {
                        close();
                    }
                    have ((j + 1) as int32) != 1 by { rewrite(j, 2); close(); }
                    have separate(memory((tmp as (uint8*))[j + 1]), memory((tmp as (uint8*))[1u64])) by {
                        apply(separation::separate_elements(tmp, (j + 1 : int32), 1));
                    }
                    have separate(statement(22).statement(1).footprint, memory((tmp as (uint8*))[1u64])) by {
                        close();
                    }
                    have (tmp as (uint8*))[1u64] == at(fmt, (tmp as (uint8*))[1u64]) by {
                        close();
                    }
                    have (tmp as (uint8*))[1u64] != 0u8 by { close(); }
                    have defined((tmp as (uint8*))[1u64]) by {
                        close();
                    }
                    have ((j + 1) as int32) != 2 by { rewrite(j, 2); close(); }
                    have separate(memory((tmp as (uint8*))[j + 1]), memory((tmp as (uint8*))[2u64])) by {
                        apply(separation::separate_elements(tmp, (j + 1 : int32), 2));
                    }
                    have separate(statement(22).statement(1).footprint, memory((tmp as (uint8*))[2u64])) by {
                        close();
                    }
                    have (tmp as (uint8*))[2u64] == at(fmt, (tmp as (uint8*))[2u64]) by {
                        close();
                    }
                    have (tmp as (uint8*))[2u64] != 0u8 by { close(); }
                    have defined((tmp as (uint8*))[2u64]) by {
                        close();
                    }
                    have &(tmp as (uint8*))[j + 1] == &(tmp as (uint8*))[3u64] by { rewrite(j, 2); close(); }
                    have defined((tmp as (uint8*))[3u64]) by {
                        rewrite(&(tmp as (uint8*))[3u64], &(tmp as (uint8*))[j + 1]);
                        close();
                    }
                    have (tmp as (uint8*))[3u64] == 0u8 by {
                        rewrite(&(tmp as (uint8*))[3u64], &(tmp as (uint8*))[j + 1]);
                        close();
                    }
                    have tmp_len(j) == 3u64 by { rewrite(j, 2); reveal(tmp_len(2)); close(); }
                    have (tmp as (uint8*))[tmp_len(j)] == 0u8 by { rewrite(tmp_len(j), 3u64); close(); }
                    have to_integer(tmp_len(j)) + 1 <= 18446744073709551615;
                    have forall (k: uint64) { 0u64 <= k and k < 3u64 implies (tmp as (uint8*))[k] != 0u8 } by { enumerate(); }
                    have forall (k: uint64) { 0u64 <= k and k < 4u64 implies defined((tmp as (uint8*))[k]) } by { enumerate(); }
                    have forall (k: uint64) { 0u64 <= k and k < tmp_len(j) implies (tmp as (uint8*))[k] != 0u8 } by {
                        intro() {
                            intro() {
                                have k < 3u64 by { deduce(k < tmp_len(j), tmp_len(j) == 3u64); }
                                instantiate(forall (k: uint64) { 0u64 <= k and k < 3u64 implies (tmp as (uint8*))[k] != 0u8 }, k);
                                close();
                            }
                        }
                    }
                    have forall (k: uint64) { 0u64 <= k and k < tmp_len(j) + 1u64 implies defined((tmp as (uint8*))[k]) } by {
                        intro() {
                            intro() {
                                have k < 4u64 by { deduce(k < tmp_len(j) + 1u64, tmp_len(j) == 3u64); }
                                instantiate(forall (k: uint64) { 0u64 <= k and k < 4u64 implies defined((tmp as (uint8*))[k]) }, k);
                                close();
                            }
                        }
                    }
                }
            }
            false => {
                have j == 0;
                have tmp_len(j) == 0u64 by { rewrite(j, 0); reveal(tmp_len(0)); close(); }
                have (tmp as (uint8*))[tmp_len(j)] == 0u8 by { rewrite(tmp_len(j), 0u64); close(); }
                have to_integer(tmp_len(j)) + 1 <= 18446744073709551615;
                have forall (k: uint64) { 0u64 <= k and k < tmp_len(j) implies (tmp as (uint8*))[k] != 0u8 } by {
                    intro() {
                        intro() {
                            have false by { deduce(k < tmp_len(j), tmp_len(j) == 0u64); }
                            close();
                        }
                    }
                }
                have forall (k: uint64) { 0u64 <= k and k < tmp_len(j) + 1u64 implies defined((tmp as (uint8*))[k]) } by {
                    intro() {
                        intro() {
                            have k < 1u64 by { deduce(k < tmp_len(j) + 1u64, tmp_len(j) == 0u64); }
                            have k == 0u64 by { deduce(k < 1u64); }
                            rewrite(k, 0u64);
                            close();
                        }
                    }
                }
            }
        }
// Literals 0..8 are the decimal units, 9..17 the binary units and
// 19 the fallback. Literals 21/22 select the space and 23/24 the B.
        have forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(tmp_len(j) + 1u64) implies defined((tmp as (uint8*))[k]) } by {
            intro() { intro() {
                have k < tmp_len(j) + 1u64 by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < tmp_len(j) + 1u64 implies defined((tmp as (uint8*))[k]) }, k);
                close();
            } }
        }
        have stdio::decimal_length(size as uint32 as uint64) <= 20u64 by {
            reveal(stdio::decimal_length(size as uint32 as uint64));
            have stdio::decimal_length(size as uint32 as uint64) <= 20u64;
            close();
        }
        have len as uint64 != 0u64;
        if 9 <= i {
            step();
            step();
            if (units & 1073741824u32) != 0u32 {
                if (units & 2147483648u32) != 0u32 {
                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(19) as (const uint8*), 3u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                    step(snprintf, {
                        count: 4,
                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(3u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(19) as (const uint8*), 3u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                    });
                    step_until(function.exit);
                    close();
                } else {
                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(19) as (const uint8*), 3u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                    step(snprintf, {
                        count: 4,
                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(3u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(19) as (const uint8*), 3u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                    });
                    step_until(function.exit);
                    close();
                }
            } else {
                if (units & 2147483648u32) != 0u32 {
                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(19) as (const uint8*), 3u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                    step(snprintf, {
                        count: 4,
                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(3u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(19) as (const uint8*), 3u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                    });
                    step_until(function.exit);
                    close();
                } else {
                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(19) as (const uint8*), 3u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                    step(snprintf, {
                        count: 4,
                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(3u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(19) as (const uint8*), 3u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                    });
                    step_until(function.exit);
                    close();
                }
            }
        } else {
            step();
            have 0 <= i;
            have i <= 8 by { deduce(not (9 <= i)); }
            if (units & 1u32) == 1u32 {
                if 4 <= i {
                    if i == 4 {
                        step();
                        step();
                        if (units & 1073741824u32) != 0u32 {
                            if (units & 2147483648u32) != 0u32 {
                                format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(13) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                step(snprintf, {
                                    count: 4,
                                    lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(2u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                    fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(13) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                });
                                step_until(function.exit);
                                close();
                            } else {
                                format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(13) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                step(snprintf, {
                                    count: 4,
                                    lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(2u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                    fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(13) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                });
                                step_until(function.exit);
                                close();
                            }
                        } else {
                            if (units & 2147483648u32) != 0u32 {
                                format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(13) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                step(snprintf, {
                                    count: 4,
                                    lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                    fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(13) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                });
                                step_until(function.exit);
                                close();
                            } else {
                                format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(13) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                step(snprintf, {
                                    count: 4,
                                    lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                    fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(13) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                });
                                step_until(function.exit);
                                close();
                            }
                        }
                    } else {
                        have 5 <= i by { deduce(4 <= i, i != 4); }
                        if i == 5 {
                            step();
                            step();
                            if (units & 1073741824u32) != 0u32 {
                                if (units & 2147483648u32) != 0u32 {
                                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(14) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                    step(snprintf, {
                                        count: 4,
                                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(2u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(14) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                    });
                                    step_until(function.exit);
                                    close();
                                } else {
                                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(14) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                    step(snprintf, {
                                        count: 4,
                                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(2u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(14) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                    });
                                    step_until(function.exit);
                                    close();
                                }
                            } else {
                                if (units & 2147483648u32) != 0u32 {
                                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(14) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                    step(snprintf, {
                                        count: 4,
                                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(14) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                    });
                                    step_until(function.exit);
                                    close();
                                } else {
                                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(14) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                    step(snprintf, {
                                        count: 4,
                                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(14) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                    });
                                    step_until(function.exit);
                                    close();
                                }
                            }
                        } else {
                            have 6 <= i by { deduce(5 <= i, i != 5); }
                            if i == 6 {
                                step();
                                step();
                                if (units & 1073741824u32) != 0u32 {
                                    if (units & 2147483648u32) != 0u32 {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(15) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(2u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(15) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    } else {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(15) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(2u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(15) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    }
                                } else {
                                    if (units & 2147483648u32) != 0u32 {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(15) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(15) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    } else {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(15) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(15) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    }
                                }
                            } else {
                                have 7 <= i by { deduce(6 <= i, i != 6); }
                                if i == 7 {
                                    step();
                                    step();
                                    if (units & 1073741824u32) != 0u32 {
                                        if (units & 2147483648u32) != 0u32 {
                                            format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(16) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                            step(snprintf, {
                                                count: 4,
                                                lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(2u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                                fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(16) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                            });
                                            step_until(function.exit);
                                            close();
                                        } else {
                                            format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(16) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                            step(snprintf, {
                                                count: 4,
                                                lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(2u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                                fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(16) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                            });
                                            step_until(function.exit);
                                            close();
                                        }
                                    } else {
                                        if (units & 2147483648u32) != 0u32 {
                                            format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(16) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                            step(snprintf, {
                                                count: 4,
                                                lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                                fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(16) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                            });
                                            step_until(function.exit);
                                            close();
                                        } else {
                                            format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(16) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                            step(snprintf, {
                                                count: 4,
                                                lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                                fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(16) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                            });
                                            step_until(function.exit);
                                            close();
                                        }
                                    }
                                } else {
                                    have 8 <= i by { deduce(7 <= i, i != 7); }
                                    have i == 8 by { deduce(8 <= i, i <= 8); }
                                    step();
                                    step();
                                    if (units & 1073741824u32) != 0u32 {
                                        if (units & 2147483648u32) != 0u32 {
                                            format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(17) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                            step(snprintf, {
                                                count: 4,
                                                lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(2u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                                fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(17) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                            });
                                            step_until(function.exit);
                                            close();
                                        } else {
                                            format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(17) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                            step(snprintf, {
                                                count: 4,
                                                lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(2u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                                fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(17) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                            });
                                            step_until(function.exit);
                                            close();
                                        }
                                    } else {
                                        if (units & 2147483648u32) != 0u32 {
                                            format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(17) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                            step(snprintf, {
                                                count: 4,
                                                lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                                fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(17) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                            });
                                            step_until(function.exit);
                                            close();
                                        } else {
                                            format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(17) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                            step(snprintf, {
                                                count: 4,
                                                lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                                fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(17) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                            });
                                            step_until(function.exit);
                                            close();
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else {
                    if i == 0 {
                        step();
                        step();
                        if (units & 1073741824u32) != 0u32 {
                            if (units & 2147483648u32) != 0u32 {
                                format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(9) as (const uint8*), 0u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                step(snprintf, {
                                    count: 4,
                                    lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                    fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(9) as (const uint8*), 0u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                });
                                step_until(function.exit);
                                close();
                            } else {
                                format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(9) as (const uint8*), 0u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                step(snprintf, {
                                    count: 4,
                                    lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                    fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(9) as (const uint8*), 0u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                });
                                step_until(function.exit);
                                close();
                            }
                        } else {
                            if (units & 2147483648u32) != 0u32 {
                                format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(9) as (const uint8*), 0u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                step(snprintf, {
                                    count: 4,
                                    lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                    fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(9) as (const uint8*), 0u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                });
                                step_until(function.exit);
                                close();
                            } else {
                                format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(9) as (const uint8*), 0u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                step(snprintf, {
                                    count: 4,
                                    lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                    fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(9) as (const uint8*), 0u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                });
                                step_until(function.exit);
                                close();
                            }
                        }
                    } else {
                        have 1 <= i by { deduce(0 <= i, i != 0); }
                        if i == 1 {
                            step();
                            step();
                            if (units & 1073741824u32) != 0u32 {
                                if (units & 2147483648u32) != 0u32 {
                                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(10) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                    step(snprintf, {
                                        count: 4,
                                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(2u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(10) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                    });
                                    step_until(function.exit);
                                    close();
                                } else {
                                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(10) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                    step(snprintf, {
                                        count: 4,
                                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(2u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(10) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                    });
                                    step_until(function.exit);
                                    close();
                                }
                            } else {
                                if (units & 2147483648u32) != 0u32 {
                                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(10) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                    step(snprintf, {
                                        count: 4,
                                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(10) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                    });
                                    step_until(function.exit);
                                    close();
                                } else {
                                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(10) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                    step(snprintf, {
                                        count: 4,
                                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(10) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                    });
                                    step_until(function.exit);
                                    close();
                                }
                            }
                        } else {
                            have 2 <= i by { deduce(1 <= i, i != 1); }
                            if i == 2 {
                                step();
                                step();
                                if (units & 1073741824u32) != 0u32 {
                                    if (units & 2147483648u32) != 0u32 {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(11) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(2u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(11) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    } else {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(11) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(2u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(11) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    }
                                } else {
                                    if (units & 2147483648u32) != 0u32 {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(11) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(11) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    } else {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(11) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(11) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    }
                                }
                            } else {
                                have 3 <= i by { deduce(2 <= i, i != 2); }
                                have i == 3 by { deduce(3 <= i, not (4 <= i)); }
                                step();
                                step();
                                if (units & 1073741824u32) != 0u32 {
                                    if (units & 2147483648u32) != 0u32 {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(12) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(2u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(12) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    } else {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(12) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(2u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(12) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    }
                                } else {
                                    if (units & 2147483648u32) != 0u32 {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(12) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(12) as (const uint8*), 2u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    } else {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(12) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(12) as (const uint8*), 2u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    }
                                }
                            }
                        }
                    }
                }
            } else {
                if 4 <= i {
                    if i == 4 {
                        step();
                        step();
                        if (units & 1073741824u32) != 0u32 {
                            if (units & 2147483648u32) != 0u32 {
                                format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(4) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                step(snprintf, {
                                    count: 4,
                                    lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                    fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(4) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                });
                                step_until(function.exit);
                                close();
                            } else {
                                format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(4) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                step(snprintf, {
                                    count: 4,
                                    lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                    fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(4) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                });
                                step_until(function.exit);
                                close();
                            }
                        } else {
                            if (units & 2147483648u32) != 0u32 {
                                format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(4) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                step(snprintf, {
                                    count: 4,
                                    lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                    fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(4) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                });
                                step_until(function.exit);
                                close();
                            } else {
                                format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(4) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                step(snprintf, {
                                    count: 4,
                                    lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                    fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(4) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                });
                                step_until(function.exit);
                                close();
                            }
                        }
                    } else {
                        have 5 <= i by { deduce(4 <= i, i != 4); }
                        if i == 5 {
                            step();
                            step();
                            if (units & 1073741824u32) != 0u32 {
                                if (units & 2147483648u32) != 0u32 {
                                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(5) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                    step(snprintf, {
                                        count: 4,
                                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(5) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                    });
                                    step_until(function.exit);
                                    close();
                                } else {
                                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(5) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                    step(snprintf, {
                                        count: 4,
                                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(5) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                    });
                                    step_until(function.exit);
                                    close();
                                }
                            } else {
                                if (units & 2147483648u32) != 0u32 {
                                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(5) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                    step(snprintf, {
                                        count: 4,
                                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(5) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                    });
                                    step_until(function.exit);
                                    close();
                                } else {
                                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(5) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                    step(snprintf, {
                                        count: 4,
                                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(5) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                    });
                                    step_until(function.exit);
                                    close();
                                }
                            }
                        } else {
                            have 6 <= i by { deduce(5 <= i, i != 5); }
                            if i == 6 {
                                step();
                                step();
                                if (units & 1073741824u32) != 0u32 {
                                    if (units & 2147483648u32) != 0u32 {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(6) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(6) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    } else {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(6) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(6) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    }
                                } else {
                                    if (units & 2147483648u32) != 0u32 {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(6) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(6) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    } else {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(6) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(6) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    }
                                }
                            } else {
                                have 7 <= i by { deduce(6 <= i, i != 6); }
                                if i == 7 {
                                    step();
                                    step();
                                    if (units & 1073741824u32) != 0u32 {
                                        if (units & 2147483648u32) != 0u32 {
                                            format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(7) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                            step(snprintf, {
                                                count: 4,
                                                lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                                fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(7) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                            });
                                            step_until(function.exit);
                                            close();
                                        } else {
                                            format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(7) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                            step(snprintf, {
                                                count: 4,
                                                lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                                fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(7) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                            });
                                            step_until(function.exit);
                                            close();
                                        }
                                    } else {
                                        if (units & 2147483648u32) != 0u32 {
                                            format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(7) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                            step(snprintf, {
                                                count: 4,
                                                lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                                fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(7) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                            });
                                            step_until(function.exit);
                                            close();
                                        } else {
                                            format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(7) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                            step(snprintf, {
                                                count: 4,
                                                lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                                fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(7) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                            });
                                            step_until(function.exit);
                                            close();
                                        }
                                    }
                                } else {
                                    have 8 <= i by { deduce(7 <= i, i != 7); }
                                    have i == 8 by { deduce(8 <= i, i <= 8); }
                                    step();
                                    step();
                                    if (units & 1073741824u32) != 0u32 {
                                        if (units & 2147483648u32) != 0u32 {
                                            format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(8) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                            step(snprintf, {
                                                count: 4,
                                                lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                                fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(8) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                            });
                                            step_until(function.exit);
                                            close();
                                        } else {
                                            format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(8) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                            step(snprintf, {
                                                count: 4,
                                                lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                                fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(8) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                            });
                                            step_until(function.exit);
                                            close();
                                        }
                                    } else {
                                        if (units & 2147483648u32) != 0u32 {
                                            format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(8) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                            step(snprintf, {
                                                count: 4,
                                                lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                                fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(8) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                            });
                                            step_until(function.exit);
                                            close();
                                        } else {
                                            format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(8) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                            step(snprintf, {
                                                count: 4,
                                                lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                                fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(8) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                            });
                                            step_until(function.exit);
                                            close();
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else {
                    if i == 0 {
                        step();
                        step();
                        if (units & 1073741824u32) != 0u32 {
                            if (units & 2147483648u32) != 0u32 {
                                format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(0) as (const uint8*), 0u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                step(snprintf, {
                                    count: 4,
                                    lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                    fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(0) as (const uint8*), 0u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                });
                                step_until(function.exit);
                                close();
                            } else {
                                format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(0) as (const uint8*), 0u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                step(snprintf, {
                                    count: 4,
                                    lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                    fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(0) as (const uint8*), 0u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                });
                                step_until(function.exit);
                                close();
                            }
                        } else {
                            if (units & 2147483648u32) != 0u32 {
                                format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(0) as (const uint8*), 0u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                step(snprintf, {
                                    count: 4,
                                    lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                    fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(0) as (const uint8*), 0u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                });
                                step_until(function.exit);
                                close();
                            } else {
                                format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(0) as (const uint8*), 0u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                step(snprintf, {
                                    count: 4,
                                    lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                    fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(0) as (const uint8*), 0u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                });
                                step_until(function.exit);
                                close();
                            }
                        }
                    } else {
                        have 1 <= i by { deduce(0 <= i, i != 0); }
                        if i == 1 {
                            step();
                            step();
                            if (units & 1073741824u32) != 0u32 {
                                if (units & 2147483648u32) != 0u32 {
                                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(1) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                    step(snprintf, {
                                        count: 4,
                                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(1) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                    });
                                    step_until(function.exit);
                                    close();
                                } else {
                                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(1) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                    step(snprintf, {
                                        count: 4,
                                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(1) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                    });
                                    step_until(function.exit);
                                    close();
                                }
                            } else {
                                if (units & 2147483648u32) != 0u32 {
                                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(1) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                    step(snprintf, {
                                        count: 4,
                                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(1) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                    });
                                    step_until(function.exit);
                                    close();
                                } else {
                                    format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(1) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                    step(snprintf, {
                                        count: 4,
                                        lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                        fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(1) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                    });
                                    step_until(function.exit);
                                    close();
                                }
                            }
                        } else {
                            have 2 <= i by { deduce(1 <= i, i != 1); }
                            if i == 2 {
                                step();
                                step();
                                if (units & 1073741824u32) != 0u32 {
                                    if (units & 2147483648u32) != 0u32 {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(2) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(2) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    } else {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(2) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(2) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    }
                                } else {
                                    if (units & 2147483648u32) != 0u32 {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(2) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(2) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    } else {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(2) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(2) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    }
                                }
                            } else {
                                have 3 <= i by { deduce(2 <= i, i != 2); }
                                have i == 3 by { deduce(3 <= i, not (4 <= i)); }
                                step();
                                step();
                                if (units & 1073741824u32) != 0u32 {
                                    if (units & 2147483648u32) != 0u32 {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(3) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(3) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    } else {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(3) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(0u64, List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(21) as (const uint8*), 0u64, string_get_size.string_literal(3) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    }
                                } else {
                                    if (units & 2147483648u32) != 0u32 {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(3) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Cons(0u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(3) as (const uint8*), 1u64, string_get_size.string_literal(23) as (const uint8*), 0u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    } else {
                                        format_plan(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(3) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64);
                                        step(snprintf, {
                                            count: 4,
                                            lengths: List<uint64>::Cons(tmp_len(j), List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Cons(1u64, List<uint64>::Nil)))),
                                            fields: size_fields(size as uint32, tmp as (const uint8*), tmp_len(j), string_get_size.string_literal(22) as (const uint8*), 1u64, string_get_size.string_literal(3) as (const uint8*), 1u64, string_get_size.string_literal(24) as (const uint8*), 1u64)
                                        });
                                        step_until(function.exit);
                                        close();
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

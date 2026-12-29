verifying "cJSON.c";
import "cjson-utf16-literal-to-utf8.click";
import "cjson-escape-bytes.click";
import click::integer;
import click::list;
import click::nat;

function byte_at(text: List<uint8>, i: Integer) -> uint8
    decreases text
{
    match text {
        List::Nil => 0u8,
        List::Cons(b, tail) => if i == 0 { b } else { byte_at(tail, i - 1) },
    }
}

function entry(xs: List<Integer>, i: Integer) -> Integer
    decreases xs
{
    match xs {
        List::Nil => 0,
        List::Cons(x, tail) => if i == 0 { x } else { entry(tail, i - 1) },
    }
}

function size(xs: List<Integer>) -> Integer
    decreases xs
{
    match xs {
        List::Nil => 0,
        List::Cons(x, tail) => 1 + size(tail),
    }
}

// The code unit written by the four hex digits of the \u escape at p.
function unit_at(text: List<uint8>, p: Integer) -> Integer {
    escape_code(byte_at(text, p + 2), byte_at(text, p + 3), byte_at(text, p + 4), byte_at(text, p + 5))
}

function utf8(c: Integer) -> List<Integer> {
    if c < 128 { List<Integer>::Cons(c, List<Integer>::Nil) } else {
        if c < 2048 {
            List<Integer>::Cons(192 + truncating_quotient(c, 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil))
        } else {
            if c < 65536 {
                List<Integer>::Cons(224 + truncating_quotient(c, 4096), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)))
            } else {
                List<Integer>::Cons(240 + truncating_quotient(c, 262144), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil))))
            }
        }
    }
}

// The UTF-8 bytes the token at p decodes to.
function token_bytes(text: List<uint8>, p: Integer) -> List<Integer> {
    if byte_at(text, p) == 92 {
        if byte_at(text, p + 1) == 117 {
            if unit_at(text, p) < 55296 { utf8(unit_at(text, p)) } else { if 57343 < unit_at(text, p) { utf8(unit_at(text, p)) } else { utf8(pair_code(unit_at(text, p), unit_at(text, p + 6))) } }
        } else { List<Integer>::Cons(to_integer(decode_simple(byte_at(text, p + 1))), List<Integer>::Nil) }
    } else { List<Integer>::Cons(to_integer(byte_at(text, p)), List<Integer>::Nil) }
}

function token_length(text: List<uint8>, p: Integer) -> Integer {
    if byte_at(text, p) == 92 {
        if byte_at(text, p + 1) == 117 {
            if unit_at(text, p) < 55296 { 6 } else { if 57343 < unit_at(text, p) { 6 } else { 12 } }
        } else { 2 }
    } else { 1 }
}

// Pass one covers a token in this many scan steps.
function token_steps(text: List<uint8>, p: Integer) -> Integer {
    if byte_at(text, p) == 92 {
        if byte_at(text, p + 1) == 117 {
            if unit_at(text, p) < 55296 { 5 } else { if 57343 < unit_at(text, p) { 5 } else { 10 } }
        } else { 1 }
    } else { 1 }
}

// The high surrogate at p has its low half before stop.
function paired(text: List<uint8>, p: Integer, stop: Integer) -> Bool {
    if 56319 < unit_at(text, p) { false } else {
        if stop < p + 12 { false } else {
            if byte_at(text, p + 6) == 92 {
                if byte_at(text, p + 7) == 117 {
                    if unit_at(text, p + 6) < 56320 { false } else { unit_at(text, p + 6) <= 57343 }
                } else { false }
            } else { false }
        }
    }
}

// cJSON accepts the token at p. A \u whose digits are not all hexadecimal
// decodes as code unit zero, as cJSON does.
function token_ok(text: List<uint8>, p: Integer, stop: Integer) -> Bool {
    if byte_at(text, p) == 92 {
        if byte_at(text, p + 1) == 117 {
            if unit_at(text, p) < 55296 { true } else { if 57343 < unit_at(text, p) { true } else { paired(text, p, stop) } }
        } else { simple_escape(byte_at(text, p + 1)) }
    } else { true }
}

// The input position after the first t tokens of a string opened at offset start.
function token_start(text: List<uint8>, start: uint64, t: Nat) -> Integer
    decreases t
{
    match t {
        Nat::Zero => to_integer(start) + 1,
        Nat::Succ(s) => token_start(text, start, s) + token_length(text, token_start(text, start, s)),
    }
}

function steps_before(text: List<uint8>, start: uint64, t: Nat) -> Integer
    decreases t
{
    match t {
        Nat::Zero => 0,
        Nat::Succ(s) => steps_before(text, start, s) + token_steps(text, token_start(text, start, s)),
    }
}

function decoded(text: List<uint8>, start: uint64, t: Nat) -> List<Integer>
    decreases t
{
    match t {
        Nat::Zero => List<Integer>::Nil,
        Nat::Succ(s) => list::append(decoded(text, start, s), token_bytes(text, token_start(text, start, s))),
    }
}

function tokens_ok(text: List<uint8>, start: uint64, t: Nat, stop: Integer) -> Bool
    decreases t
{
    match t {
        Nat::Zero => true,
        Nat::Succ(s) => if tokens_ok(text, start, s, stop) { token_ok(text, token_start(text, start, s), stop) } else { false },
    }
}

function digits_ok(text: List<uint8>, p: Integer, stop: Integer) -> Bool {
    if stop < p + 6 { false } else {
        if byte_at(text, p + 2) == 92 { false } else {
            if byte_at(text, p + 3) == 92 { false } else {
                if byte_at(text, p + 4) == 92 { false } else { byte_at(text, p + 5) != 92 }
            }
        }
    }
}

// Pass one can step from p: the string has not closed, a backslash has its
// selector, and a \u has four bytes with no backslash before stop.
function step_ok(text: List<uint8>, p: Integer, stop: Integer) -> Bool {
    if p < stop {
        if byte_at(text, p) == 34 { false } else {
            if byte_at(text, p) == 92 {
                if stop < p + 2 { false } else {
                    if byte_at(text, p + 1) == 117 { digits_ok(text, p, stop) } else { true }
                }
            } else { true }
        }
    } else { false }
}

function step_width(text: List<uint8>, p: Integer) -> Integer {
    if byte_at(text, p) == 92 { 2 } else { 1 }
}

function scans(text: List<uint8>, p: Integer, n: Nat, stop: Integer) -> Bool
    decreases n
{
    match n {
        Nat::Zero => p == stop,
        Nat::Succ(m) => if step_ok(text, p, stop) { scans(text, p + step_width(text, p), m, stop) } else { false },
    }
}

// token_start as the machine offset C uses.
function token_advance(text: List<uint8>, p: Integer) -> uint64 {
    if byte_at(text, p) == 92 {
        if byte_at(text, p + 1) == 117 {
            if unit_at(text, p) < 55296 { 6u64 } else { if 57343 < unit_at(text, p) { 6u64 } else { 12u64 } }
        } else { 2u64 }
    } else { 1u64 }
}

function token_offset(text: List<uint8>, start: uint64, t: Nat) -> uint64
    decreases t
{
    match t {
        Nat::Zero => start + 1u64,
        Nat::Succ(s) => token_offset(text, start, s) + token_advance(text, token_start(text, start, s)),
    }
}

// n scan steps lead from p to the closing quote at stop.
function closes(text: List<uint8>, p: Integer, n: Integer, stop: Integer) -> Bool {
    if 0 <= n { scans(text, p, to_nat(n), stop) } else { false }
}

theorem size_nil() {
    ensures size(List<Integer>::Nil) == 0 by { reveal(size(List<Integer>::Nil)); close(); }
}

theorem size_cons(x: Integer, tail: List<Integer>) {
    ensures size(List<Integer>::Cons(x, tail)) == 1 + size(tail) by { reveal(size(List<Integer>::Cons(x, tail))); close(); }
}

theorem entry_first(x: Integer, tail: List<Integer>) {
    ensures entry(List<Integer>::Cons(x, tail), 0) == x by { reveal(entry(List<Integer>::Cons(x, tail), 0)); close(); }
}

theorem entry_later(x: Integer, tail: List<Integer>, i: Integer) {
    requires i != 0;
    ensures entry(List<Integer>::Cons(x, tail), i) == entry(tail, i - 1) by {
        reveal(entry(List<Integer>::Cons(x, tail), i));
        have not (i == 0) by { close(); }
        have (if i == 0 { x } else { entry(tail, i - 1) }) == entry(tail, i - 1) by { close(); }
        close();
    }
}

theorem size_nonnegative(xs: List<Integer>) {
    ensures 0 <= size(xs) by {
        let ih = induct(xs);
        match xs {
            List::Nil => { apply(size_nil()); close(); }
            List::Cons(x, tail) => { apply(ih(tail)); apply(size_cons(x, tail)); close(); }
        }
    }
}

theorem size_append(xs: List<Integer>, ys: List<Integer>) {
    ensures size(list::append(xs, ys)) == size(xs) + size(ys) by {
        let ih = induct(xs);
        match xs {
            List::Nil => {
                apply(list::append_left_identity(ys));
                apply(size_nil());
                rewrite(list::append(List<Integer>::Nil, ys), ys);
                close();
            }
            List::Cons(x, tail) => {
                apply(ih(tail));
                apply(list::append_cons(x, tail, ys));
                apply(size_cons(x, tail));
                apply(size_cons(x, list::append(tail, ys)));
                rewrite(list::append(List<Integer>::Cons(x, tail), ys), List<Integer>::Cons(x, list::append(tail, ys)));
                close();
            }
        }
    }
}

theorem entry_append_left(xs: List<Integer>, ys: List<Integer>, i: Integer) {
    requires 0 <= i and i < size(xs);
    ensures entry(list::append(xs, ys), i) == entry(xs, i) by {
        let ih = induct(xs);
        match xs {
            List::Nil => { apply(size_nil()); close(); }
            List::Cons(x, tail) => {
                apply(list::append_cons(x, tail, ys));
                apply(size_cons(x, tail));
                rewrite(list::append(List<Integer>::Cons(x, tail), ys), List<Integer>::Cons(x, list::append(tail, ys)));
                if i == 0 {
                    apply(entry_first(x, tail));
                    apply(entry_first(x, list::append(tail, ys)));
                    rewrite(i, 0);
                    close();
                } else {
                    have 0 <= i - 1 and i - 1 < size(tail) by { close(); }
                    apply(ih(tail, ys, i - 1));
                    apply(entry_later(x, tail, i));
                    apply(entry_later(x, list::append(tail, ys), i));
                    close();
                }
            }
        }
    }
}

theorem entry_append_right(xs: List<Integer>, ys: List<Integer>, i: Integer) {
    requires size(xs) <= i;
    ensures entry(list::append(xs, ys), i) == entry(ys, i - size(xs)) by {
        let ih = induct(xs);
        match xs {
            List::Nil => {
                apply(list::append_left_identity(ys));
                apply(size_nil());
                rewrite(list::append(List<Integer>::Nil, ys), ys);
                have i - size(List<Integer>::Nil) == i by { close(); }
                rewrite(i - size(List<Integer>::Nil), i);
                close();
            }
            List::Cons(x, tail) => {
                apply(list::append_cons(x, tail, ys));
                apply(size_nonnegative(tail));
                apply(size_cons(x, tail));
                rewrite(list::append(List<Integer>::Cons(x, tail), ys), List<Integer>::Cons(x, list::append(tail, ys)));
                have i != 0 by { close(); }
                apply(entry_later(x, list::append(tail, ys), i));
                have size(tail) <= i - 1 by { close(); }
                apply(ih(tail, ys, i - 1));
                have i - size(List<Integer>::Cons(x, tail)) == i - 1 - size(tail) by { close(); }
                rewrite(i - size(List<Integer>::Cons(x, tail)), i - 1 - size(tail));
                close();
            }
        }
    }
}

theorem next_nat(n: Integer) {
    requires 0 <= n;
    ensures to_nat(n + 1) == Nat::Succ(to_nat(n)) by {
        apply(nat::to_integer_to_nat(n));
        apply(nat::to_integer_succ(to_nat(n)));
        apply(nat::to_nat_to_integer(Nat::Succ(to_nat(n))));
        have to_integer(Nat::Succ(to_nat(n))) == n + 1 by { close(); }
        rewrite(n + 1, to_integer(Nat::Succ(to_nat(n))));
        close();
    }
}

theorem no_tokens(text: List<uint8>, start: uint64, stop: Integer) {
    ensures token_start(text, start, Nat::Zero) == to_integer(start) + 1 and steps_before(text, start, Nat::Zero) == 0 and decoded(text, start, Nat::Zero) == List<Integer>::Nil and tokens_ok(text, start, Nat::Zero, stop) by {
        reveal(token_start(text, start, Nat::Zero));
        reveal(steps_before(text, start, Nat::Zero));
        reveal(decoded(text, start, Nat::Zero));
        reveal(tokens_ok(text, start, Nat::Zero, stop));
        close();
    }
}

theorem next_token(text: List<uint8>, start: uint64, s: Nat, stop: Integer) {
    ensures token_start(text, start, Nat::Succ(s)) == token_start(text, start, s) + token_length(text, token_start(text, start, s)) by {
        reveal(token_start(text, start, Nat::Succ(s)));
        close();
    }
    ensures steps_before(text, start, Nat::Succ(s)) == steps_before(text, start, s) + token_steps(text, token_start(text, start, s)) by {
        reveal(steps_before(text, start, Nat::Succ(s)));
        close();
    }
    ensures decoded(text, start, Nat::Succ(s)) == list::append(decoded(text, start, s), token_bytes(text, token_start(text, start, s))) by {
        reveal(decoded(text, start, Nat::Succ(s)));
        close();
    }
    ensures tokens_ok(text, start, s, stop) and token_ok(text, token_start(text, start, s), stop) implies tokens_ok(text, start, Nat::Succ(s), stop) by {
        intro() {
            reveal(tokens_ok(text, start, Nat::Succ(s), stop));
            close();
        }
    }
}

theorem literal_token(text: List<uint8>, p: Integer, stop: Integer) {
    requires byte_at(text, p) != 92;
    ensures token_ok(text, p, stop) by {
        have not (byte_at(text, p) == 92) by { close(); }
        reveal(token_ok(text, p, stop));
        close();
    }
    ensures token_length(text, p) == 1 by {
        have not (byte_at(text, p) == 92) by { close(); }
        reveal(token_length(text, p));
        close();
    }
    ensures token_steps(text, p) == 1 by {
        have not (byte_at(text, p) == 92) by { close(); }
        reveal(token_steps(text, p));
        close();
    }
    ensures token_bytes(text, p) == List<Integer>::Cons(to_integer(byte_at(text, p)), List<Integer>::Nil) by {
        have not (byte_at(text, p) == 92) by { close(); }
        reveal(token_bytes(text, p));
        close();
    }
}

theorem escape_token(text: List<uint8>, p: Integer, stop: Integer) {
    requires byte_at(text, p) == 92;
    requires byte_at(text, p + 1) != 117;
    requires simple_escape(byte_at(text, p + 1));
    ensures token_ok(text, p, stop) by {
        have not (byte_at(text, p + 1) == 117) by { close(); }
        reveal(token_ok(text, p, stop));
        close();
    }
    ensures token_length(text, p) == 2 by {
        have not (byte_at(text, p + 1) == 117) by { close(); }
        reveal(token_length(text, p));
        close();
    }
    ensures token_steps(text, p) == 1 by {
        have not (byte_at(text, p + 1) == 117) by { close(); }
        reveal(token_steps(text, p));
        close();
    }
    ensures token_bytes(text, p) == List<Integer>::Cons(to_integer(decode_simple(byte_at(text, p + 1))), List<Integer>::Nil) by {
        have not (byte_at(text, p + 1) == 117) by { close(); }
        reveal(token_bytes(text, p));
        close();
    }
}

theorem unknown_token(text: List<uint8>, p: Integer, stop: Integer) {
    requires byte_at(text, p) == 92;
    requires byte_at(text, p + 1) != 117;
    requires not simple_escape(byte_at(text, p + 1));
    ensures not token_ok(text, p, stop) by {
        have not (byte_at(text, p + 1) == 117) by { close(); }
        reveal(token_ok(text, p, stop));
        close();
    }
}

theorem unit_token(text: List<uint8>, p: Integer, stop: Integer) {
    requires byte_at(text, p) == 92 and byte_at(text, p + 1) == 117;
    requires unit_at(text, p) < 55296 or 57343 < unit_at(text, p);
    ensures token_ok(text, p, stop) by {
        if unit_at(text, p) < 55296 {
            reveal(token_ok(text, p, stop));
            close();
        } else {
            have not (unit_at(text, p) < 55296) by { close(); }
            have 57343 < unit_at(text, p) by { close(); }
            reveal(token_ok(text, p, stop));
            close();
        }
    }
    ensures token_length(text, p) == 6 by {
        if unit_at(text, p) < 55296 {
            reveal(token_length(text, p));
            close();
        } else {
            have not (unit_at(text, p) < 55296) by { close(); }
            have 57343 < unit_at(text, p) by { close(); }
            reveal(token_length(text, p));
            close();
        }
    }
    ensures token_steps(text, p) == 5 by {
        if unit_at(text, p) < 55296 {
            reveal(token_steps(text, p));
            close();
        } else {
            have not (unit_at(text, p) < 55296) by { close(); }
            have 57343 < unit_at(text, p) by { close(); }
            reveal(token_steps(text, p));
            close();
        }
    }
    ensures token_bytes(text, p) == utf8(unit_at(text, p)) by {
        if unit_at(text, p) < 55296 {
            reveal(token_bytes(text, p));
            close();
        } else {
            have not (unit_at(text, p) < 55296) by { close(); }
            have 57343 < unit_at(text, p) by { close(); }
            reveal(token_bytes(text, p));
            close();
        }
    }
}

theorem surrogate_token(text: List<uint8>, p: Integer, stop: Integer) {
    requires byte_at(text, p) == 92 and byte_at(text, p + 1) == 117;
    requires 55296 <= unit_at(text, p) and unit_at(text, p) <= 57343;
    ensures token_length(text, p) == 12 by {
        have not (unit_at(text, p) < 55296) by { close(); }
        have not (57343 < unit_at(text, p)) by { close(); }
        reveal(token_length(text, p));
        close();
    }
    ensures token_steps(text, p) == 10 by {
        have not (unit_at(text, p) < 55296) by { close(); }
        have not (57343 < unit_at(text, p)) by { close(); }
        reveal(token_steps(text, p));
        close();
    }
    ensures token_bytes(text, p) == utf8(pair_code(unit_at(text, p), unit_at(text, p + 6))) by {
        have not (unit_at(text, p) < 55296) by { close(); }
        have not (57343 < unit_at(text, p)) by { close(); }
        reveal(token_bytes(text, p));
        close();
    }
    ensures token_ok(text, p, stop) == paired(text, p, stop) by {
        have not (unit_at(text, p) < 55296) by { close(); }
        have not (57343 < unit_at(text, p)) by { close(); }
        reveal(token_ok(text, p, stop));
        close();
    }
}

theorem pair_found(text: List<uint8>, p: Integer, stop: Integer) {
    requires unit_at(text, p) <= 56319;
    requires p + 12 <= stop;
    requires byte_at(text, p + 6) == 92 and byte_at(text, p + 7) == 117;
    requires 56320 <= unit_at(text, p + 6) and unit_at(text, p + 6) <= 57343;
    ensures paired(text, p, stop) by {
        have not (56319 < unit_at(text, p)) by { close(); }
        have not (stop < p + 12) by { close(); }
        have not (unit_at(text, p + 6) < 56320) by { close(); }
        reveal(paired(text, p, stop));
        close();
    }
}

theorem pair_shape(text: List<uint8>, p: Integer, stop: Integer) {
    requires paired(text, p, stop);
    ensures unit_at(text, p) <= 56319 and p + 12 <= stop and byte_at(text, p + 6) == 92 and byte_at(text, p + 7) == 117 and 56320 <= unit_at(text, p + 6) and unit_at(text, p + 6) <= 57343 by {
        if 56319 < unit_at(text, p) {
            have not paired(text, p, stop) by { reveal(paired(text, p, stop)); close(); }
            close();
        } else {
            if stop < p + 12 {
                have not paired(text, p, stop) by { reveal(paired(text, p, stop)); close(); }
                close();
            } else {
                if byte_at(text, p + 6) == 92 {
                    if byte_at(text, p + 7) == 117 {
                        if unit_at(text, p + 6) < 56320 {
                            have not paired(text, p, stop) by { reveal(paired(text, p, stop)); close(); }
                            close();
                        } else {
                            if unit_at(text, p + 6) <= 57343 {
                                close();
                            } else {
                                have not paired(text, p, stop) by { reveal(paired(text, p, stop)); close(); }
                                close();
                            }
                        }
                    } else {
                        have not paired(text, p, stop) by { reveal(paired(text, p, stop)); close(); }
                        close();
                    }
                } else {
                    have not paired(text, p, stop) by { reveal(paired(text, p, stop)); close(); }
                    close();
                }
            }
        }
    }
}

theorem digits_shape(text: List<uint8>, p: Integer, stop: Integer) {
    requires digits_ok(text, p, stop);
    ensures p + 6 <= stop and byte_at(text, p + 2) != 92 and byte_at(text, p + 3) != 92 and byte_at(text, p + 4) != 92 and byte_at(text, p + 5) != 92 by {
        if stop < p + 6 {
            have not digits_ok(text, p, stop) by { reveal(digits_ok(text, p, stop)); close(); }
            close();
        } else {
            if byte_at(text, p + 2) == 92 {
                have not digits_ok(text, p, stop) by { reveal(digits_ok(text, p, stop)); close(); }
                close();
            } else {
                if byte_at(text, p + 3) == 92 {
                    have not digits_ok(text, p, stop) by { reveal(digits_ok(text, p, stop)); close(); }
                    close();
                } else {
                    if byte_at(text, p + 4) == 92 {
                        have not digits_ok(text, p, stop) by { reveal(digits_ok(text, p, stop)); close(); }
                        close();
                    } else {
                        if byte_at(text, p + 5) == 92 {
                            have not digits_ok(text, p, stop) by { reveal(digits_ok(text, p, stop)); close(); }
                            close();
                        } else {
                            close();
                        }
                    }
                }
            }
        }
    }
}

theorem step_shape(text: List<uint8>, p: Integer, stop: Integer) {
    requires step_ok(text, p, stop);
    ensures p < stop and byte_at(text, p) != 34 by {
        if p < stop {
            if byte_at(text, p) == 34 {
                have not step_ok(text, p, stop) by { reveal(step_ok(text, p, stop)); close(); }
                close();
            } else {
                close();
            }
        } else {
            have not step_ok(text, p, stop) by { reveal(step_ok(text, p, stop)); close(); }
            close();
        }
    }
    ensures byte_at(text, p) == 92 implies p + 2 <= stop by {
        intro() {
        if p < stop {
            if byte_at(text, p) == 34 {
                have not step_ok(text, p, stop) by { reveal(step_ok(text, p, stop)); close(); }
                close();
            } else {
                if stop < p + 2 {
                    have not step_ok(text, p, stop) by { reveal(step_ok(text, p, stop)); close(); }
                    close();
                } else {
                    close();
                }
            }
        } else {
            have not step_ok(text, p, stop) by { reveal(step_ok(text, p, stop)); close(); }
            close();
        }
        }
    }
    ensures byte_at(text, p) == 92 and byte_at(text, p + 1) == 117 implies digits_ok(text, p, stop) by {
        intro() {
        if p < stop {
            if byte_at(text, p) == 34 {
                have not step_ok(text, p, stop) by { reveal(step_ok(text, p, stop)); close(); }
                close();
            } else {
                if stop < p + 2 {
                    have not step_ok(text, p, stop) by { reveal(step_ok(text, p, stop)); close(); }
                    close();
                } else {
                    if digits_ok(text, p, stop) {
                        close();
                    } else {
                        have not step_ok(text, p, stop) by { reveal(step_ok(text, p, stop)); close(); }
                        close();
                    }
                }
            }
        } else {
            have not step_ok(text, p, stop) by { reveal(step_ok(text, p, stop)); close(); }
            close();
        }
        }
    }
}

theorem scan_done(text: List<uint8>, p: Integer, stop: Integer) {
    requires scans(text, p, Nat::Zero, stop);
    ensures p == stop by {
        reveal(scans(text, p, Nat::Zero, stop));
        close();
    }
}

theorem scan_step(text: List<uint8>, p: Integer, m: Nat, stop: Integer) {
    requires scans(text, p, Nat::Succ(m), stop);
    ensures step_ok(text, p, stop) by {
        if step_ok(text, p, stop) {
            close();
        } else {
            have not scans(text, p, Nat::Succ(m), stop) by { reveal(scans(text, p, Nat::Succ(m), stop)); close(); }
            close();
        }
    }
    ensures scans(text, p + step_width(text, p), m, stop) by {
        if step_ok(text, p, stop) {
            have scans(text, p, Nat::Succ(m), stop) == scans(text, p + step_width(text, p), m, stop) by { reveal(scans(text, p, Nat::Succ(m), stop)); close(); }
            rewrite(scans(text, p + step_width(text, p), m, stop), scans(text, p, Nat::Succ(m), stop));
            close();
        } else {
            have not scans(text, p, Nat::Succ(m), stop) by { reveal(scans(text, p, Nat::Succ(m), stop)); close(); }
            close();
        }
    }
}

theorem literal_width(text: List<uint8>, p: Integer, stop: Integer) {
    requires byte_at(text, p) != 92;
    ensures step_width(text, p) == 1 by {
        have not (byte_at(text, p) == 92) by { close(); }
        reveal(step_width(text, p));
        close();
    }
}

theorem escape_width(text: List<uint8>, p: Integer, stop: Integer) {
    requires byte_at(text, p) == 92;
    ensures step_width(text, p) == 2 by {
        reveal(step_width(text, p));
        close();
    }
}

theorem closes_nat(text: List<uint8>, p: Integer, n: Integer, stop: Integer) {
    requires closes(text, p, n, stop);
    ensures 0 <= n by {
        if 0 <= n {
            close();
        } else {
            have not closes(text, p, n, stop) by { reveal(closes(text, p, n, stop)); close(); }
            close();
        }
    }
}

theorem closes_scan(text: List<uint8>, p: Integer, n: Integer, stop: Integer) {
    requires 0 <= n;
    ensures closes(text, p, n, stop) == scans(text, p, to_nat(n), stop) by {
        reveal(closes(text, p, n, stop));
        close();
    }
}

theorem closes_position(text: List<uint8>, p: Integer, n: Integer, stop: Integer) {
    requires closes(text, p, n, stop);
    ensures n == 0 implies p == stop by {
        apply(closes_nat(text, p, n, stop));
        intro() {
        have n == 0 by { close(); }
        apply(closes_scan(text, p, n, stop));
        apply(nat::to_nat_zero());
        have scans(text, p, to_nat(n), stop) by { close(); }
        have to_nat(n) == Nat::Zero by { rewrite(n, 0); close(); }
        have scans(text, p, Nat::Zero, stop) by { rewrite(Nat::Zero, to_nat(n)); close(); }
        apply(scan_done(text, p, stop));
        close();
        }
    }
    ensures 0 < n implies step_ok(text, p, stop) and p < stop by {
        apply(closes_nat(text, p, n, stop));
        intro() {
        apply(closes_scan(text, p, n, stop));
        apply(closes_scan(text, p + step_width(text, p), n - 1, stop));
        apply(next_nat(n - 1));
        have n - 1 + 1 == n by { close(); }
        have to_nat(n) == Nat::Succ(to_nat(n - 1)) by { rewrite(n, n - 1 + 1); close(); }
        have scans(text, p, to_nat(n), stop) by { close(); }
        have scans(text, p, Nat::Succ(to_nat(n - 1)), stop) by { rewrite(Nat::Succ(to_nat(n - 1)), to_nat(n)); close(); }
        apply(scan_step(text, p, to_nat(n - 1), stop));
        apply(step_shape(text, p, stop));
        close();
        }
    }
}

theorem closes_not_done(text: List<uint8>, p: Integer, n: Integer, stop: Integer) {
    requires closes(text, p, n, stop);
    requires p < stop;
    ensures 0 < n by {
        apply(closes_nat(text, p, n, stop));
        if 0 < n {
            close();
        } else {
            have n == 0 by { close(); }
            apply(closes_scan(text, p, n, stop));
            apply(nat::to_nat_zero());
            have scans(text, p, to_nat(n), stop) by { close(); }
            have to_nat(n) == Nat::Zero by { rewrite(n, 0); close(); }
            have scans(text, p, Nat::Zero, stop) by { rewrite(Nat::Zero, to_nat(n)); close(); }
            apply(scan_done(text, p, stop));
            close();
        }
    }
}

theorem closes_advance(text: List<uint8>, p: Integer, n: Integer, stop: Integer) {
    requires 0 < n;
    requires closes(text, p, n, stop);
    ensures step_ok(text, p, stop) by {
        apply(closes_scan(text, p, n, stop));
        apply(closes_scan(text, p + step_width(text, p), n - 1, stop));
        apply(next_nat(n - 1));
        have n - 1 + 1 == n by { close(); }
        have to_nat(n) == Nat::Succ(to_nat(n - 1)) by { rewrite(n, n - 1 + 1); close(); }
        have scans(text, p, to_nat(n), stop) by { close(); }
        have scans(text, p, Nat::Succ(to_nat(n - 1)), stop) by { rewrite(Nat::Succ(to_nat(n - 1)), to_nat(n)); close(); }
        apply(scan_step(text, p, to_nat(n - 1), stop));
        close();
    }
    ensures closes(text, p + step_width(text, p), n - 1, stop) by {
        apply(closes_scan(text, p, n, stop));
        apply(closes_scan(text, p + step_width(text, p), n - 1, stop));
        apply(next_nat(n - 1));
        have n - 1 + 1 == n by { close(); }
        have to_nat(n) == Nat::Succ(to_nat(n - 1)) by { rewrite(n, n - 1 + 1); close(); }
        have scans(text, p, to_nat(n), stop) by { close(); }
        have scans(text, p, Nat::Succ(to_nat(n - 1)), stop) by { rewrite(Nat::Succ(to_nat(n - 1)), to_nat(n)); close(); }
        apply(scan_step(text, p, to_nat(n - 1), stop));
        close();
    }
}

theorem closes_literal(text: List<uint8>, p: Integer, n: Integer, stop: Integer) {
    requires closes(text, p, n, stop);
    requires p < stop;
    requires byte_at(text, p) != 92;
    ensures closes(text, p + 1, n - 1, stop) by {
        apply(closes_not_done(text, p, n, stop));
        apply(closes_advance(text, p, n, stop));
        apply(literal_width(text, p, stop));
        rewrite(1, step_width(text, p));
        close();
    }
}

theorem closes_escape(text: List<uint8>, p: Integer, n: Integer, stop: Integer) {
    requires closes(text, p, n, stop);
    requires p < stop;
    requires byte_at(text, p) == 92;
    ensures p + 2 <= stop by {
        apply(closes_not_done(text, p, n, stop));
        apply(closes_advance(text, p, n, stop));
        apply(escape_width(text, p, stop));
        have closes(text, p + 2, n - 1, stop) by { rewrite(2, step_width(text, p)); close(); }
        apply(step_shape(text, p, stop));
        close();
    }
    ensures byte_at(text, p + 1) == 117 implies digits_ok(text, p, stop) by {
        intro() {
        apply(closes_not_done(text, p, n, stop));
        apply(closes_advance(text, p, n, stop));
        apply(escape_width(text, p, stop));
        have closes(text, p + 2, n - 1, stop) by { rewrite(2, step_width(text, p)); close(); }
        apply(step_shape(text, p, stop));
        close();
        }
    }
    ensures closes(text, p + 2, n - 1, stop) by {
        apply(closes_not_done(text, p, n, stop));
        apply(closes_advance(text, p, n, stop));
        apply(escape_width(text, p, stop));
        have closes(text, p + 2, n - 1, stop) by { rewrite(2, step_width(text, p)); close(); }
        apply(step_shape(text, p, stop));
        close();
    }
}

theorem closes_unicode(text: List<uint8>, p: Integer, n: Integer, stop: Integer) {
    requires closes(text, p, n, stop);
    requires p < stop;
    requires byte_at(text, p) == 92 and byte_at(text, p + 1) == 117;
    ensures p + 6 <= stop by {
        apply(closes_not_done(text, p, n, stop));
        apply(closes_advance(text, p, n, stop));
        apply(escape_width(text, p, stop));
        have closes(text, p + 2, n - 1, stop) by { rewrite(2, step_width(text, p)); close(); }
        apply(step_shape(text, p, stop));
        have digits_ok(text, p, stop) by { close(); }
        apply(digits_shape(text, p, stop));
        have byte_at(text, p + 2) != 92 by { close(); }
        have p + 2 < stop by { close(); }
        apply(closes_literal(text, p + 2, n - 1, stop));
        have p + 2 + 1 == p + 3 by { close(); }
        have n - 1 - 1 == n - 2 by { close(); }
        have closes(text, p + 3, n - 2, stop) by { rewrite(p + 3, p + 2 + 1); rewrite(n - 2, n - 1 - 1); close(); }
        have byte_at(text, p + 3) != 92 by { close(); }
        have p + 3 < stop by { close(); }
        apply(closes_literal(text, p + 3, n - 2, stop));
        have p + 3 + 1 == p + 4 by { close(); }
        have n - 2 - 1 == n - 3 by { close(); }
        have closes(text, p + 4, n - 3, stop) by { rewrite(p + 4, p + 3 + 1); rewrite(n - 3, n - 2 - 1); close(); }
        have byte_at(text, p + 4) != 92 by { close(); }
        have p + 4 < stop by { close(); }
        apply(closes_literal(text, p + 4, n - 3, stop));
        have p + 4 + 1 == p + 5 by { close(); }
        have n - 3 - 1 == n - 4 by { close(); }
        have closes(text, p + 5, n - 4, stop) by { rewrite(p + 5, p + 4 + 1); rewrite(n - 4, n - 3 - 1); close(); }
        have byte_at(text, p + 5) != 92 by { close(); }
        have p + 5 < stop by { close(); }
        apply(closes_literal(text, p + 5, n - 4, stop));
        have p + 5 + 1 == p + 6 by { close(); }
        have n - 4 - 1 == n - 5 by { close(); }
        have closes(text, p + 6, n - 5, stop) by { rewrite(p + 6, p + 5 + 1); rewrite(n - 5, n - 4 - 1); close(); }
        close();
    }
    ensures closes(text, p + 6, n - 5, stop) by {
        apply(closes_not_done(text, p, n, stop));
        apply(closes_advance(text, p, n, stop));
        apply(escape_width(text, p, stop));
        have closes(text, p + 2, n - 1, stop) by { rewrite(2, step_width(text, p)); close(); }
        apply(step_shape(text, p, stop));
        have digits_ok(text, p, stop) by { close(); }
        apply(digits_shape(text, p, stop));
        have byte_at(text, p + 2) != 92 by { close(); }
        have p + 2 < stop by { close(); }
        apply(closes_literal(text, p + 2, n - 1, stop));
        have p + 2 + 1 == p + 3 by { close(); }
        have n - 1 - 1 == n - 2 by { close(); }
        have closes(text, p + 3, n - 2, stop) by { rewrite(p + 3, p + 2 + 1); rewrite(n - 2, n - 1 - 1); close(); }
        have byte_at(text, p + 3) != 92 by { close(); }
        have p + 3 < stop by { close(); }
        apply(closes_literal(text, p + 3, n - 2, stop));
        have p + 3 + 1 == p + 4 by { close(); }
        have n - 2 - 1 == n - 3 by { close(); }
        have closes(text, p + 4, n - 3, stop) by { rewrite(p + 4, p + 3 + 1); rewrite(n - 3, n - 2 - 1); close(); }
        have byte_at(text, p + 4) != 92 by { close(); }
        have p + 4 < stop by { close(); }
        apply(closes_literal(text, p + 4, n - 3, stop));
        have p + 4 + 1 == p + 5 by { close(); }
        have n - 3 - 1 == n - 4 by { close(); }
        have closes(text, p + 5, n - 4, stop) by { rewrite(p + 5, p + 4 + 1); rewrite(n - 4, n - 3 - 1); close(); }
        have byte_at(text, p + 5) != 92 by { close(); }
        have p + 5 < stop by { close(); }
        apply(closes_literal(text, p + 5, n - 4, stop));
        have p + 5 + 1 == p + 6 by { close(); }
        have n - 4 - 1 == n - 5 by { close(); }
        have closes(text, p + 6, n - 5, stop) by { rewrite(p + 6, p + 5 + 1); rewrite(n - 5, n - 4 - 1); close(); }
        close();
    }
}

theorem utf8_1(c: Integer) {
    requires c < 128;
    ensures size(utf8(c)) == 1 by {
        have utf8(c) == List<Integer>::Cons(c, List<Integer>::Nil) by {  reveal(utf8(c)); close(); }
        rewrite(utf8(c), List<Integer>::Cons(c, List<Integer>::Nil));
        apply(size_nil());
        apply(size_cons(c, List<Integer>::Nil));
        close();
    }
    ensures entry(utf8(c), 0) == c by {
        have utf8(c) == List<Integer>::Cons(c, List<Integer>::Nil) by {  reveal(utf8(c)); close(); }
        rewrite(utf8(c), List<Integer>::Cons(c, List<Integer>::Nil));
        apply(entry_first(c, List<Integer>::Nil));
        close();
    }
}

theorem utf8_2(c: Integer) {
    requires 128 <= c and c < 2048;
    ensures size(utf8(c)) == 2 by {
        have utf8(c) == List<Integer>::Cons(192 + truncating_quotient(c, 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)) by { have not (c < 128) by { close(); } reveal(utf8(c)); close(); }
        rewrite(utf8(c), List<Integer>::Cons(192 + truncating_quotient(c, 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)));
        apply(size_nil());
        apply(size_cons(128 + truncating_remainder(c, 64), List<Integer>::Nil));
        apply(size_cons(192 + truncating_quotient(c, 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)));
        close();
    }
    ensures entry(utf8(c), 0) == 192 + truncating_quotient(c, 64) by {
        have utf8(c) == List<Integer>::Cons(192 + truncating_quotient(c, 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)) by { have not (c < 128) by { close(); } reveal(utf8(c)); close(); }
        rewrite(utf8(c), List<Integer>::Cons(192 + truncating_quotient(c, 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)));
        apply(entry_first(192 + truncating_quotient(c, 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)));
        close();
    }
    ensures entry(utf8(c), 1) == 128 + truncating_remainder(c, 64) by {
        have utf8(c) == List<Integer>::Cons(192 + truncating_quotient(c, 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)) by { have not (c < 128) by { close(); } reveal(utf8(c)); close(); }
        rewrite(utf8(c), List<Integer>::Cons(192 + truncating_quotient(c, 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)));
        apply(entry_later(192 + truncating_quotient(c, 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil), 1));
        apply(entry_first(128 + truncating_remainder(c, 64), List<Integer>::Nil));
        close();
    }
}

theorem utf8_3(c: Integer) {
    requires 2048 <= c and c < 65536;
    ensures size(utf8(c)) == 3 by {
        have utf8(c) == List<Integer>::Cons(224 + truncating_quotient(c, 4096), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil))) by { have not (c < 128) by { close(); } have not (c < 2048) by { close(); } reveal(utf8(c)); close(); }
        rewrite(utf8(c), List<Integer>::Cons(224 + truncating_quotient(c, 4096), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil))));
        apply(size_nil());
        apply(size_cons(128 + truncating_remainder(c, 64), List<Integer>::Nil));
        apply(size_cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)));
        apply(size_cons(224 + truncating_quotient(c, 4096), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil))));
        close();
    }
    ensures entry(utf8(c), 0) == 224 + truncating_quotient(c, 4096) by {
        have utf8(c) == List<Integer>::Cons(224 + truncating_quotient(c, 4096), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil))) by { have not (c < 128) by { close(); } have not (c < 2048) by { close(); } reveal(utf8(c)); close(); }
        rewrite(utf8(c), List<Integer>::Cons(224 + truncating_quotient(c, 4096), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil))));
        apply(entry_first(224 + truncating_quotient(c, 4096), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil))));
        close();
    }
    ensures entry(utf8(c), 1) == 128 + truncating_remainder(truncating_quotient(c, 64), 64) by {
        have utf8(c) == List<Integer>::Cons(224 + truncating_quotient(c, 4096), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil))) by { have not (c < 128) by { close(); } have not (c < 2048) by { close(); } reveal(utf8(c)); close(); }
        rewrite(utf8(c), List<Integer>::Cons(224 + truncating_quotient(c, 4096), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil))));
        apply(entry_later(224 + truncating_quotient(c, 4096), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)), 1));
        apply(entry_first(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)));
        close();
    }
    ensures entry(utf8(c), 2) == 128 + truncating_remainder(c, 64) by {
        have utf8(c) == List<Integer>::Cons(224 + truncating_quotient(c, 4096), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil))) by { have not (c < 128) by { close(); } have not (c < 2048) by { close(); } reveal(utf8(c)); close(); }
        rewrite(utf8(c), List<Integer>::Cons(224 + truncating_quotient(c, 4096), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil))));
        apply(entry_later(224 + truncating_quotient(c, 4096), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)), 2));
        apply(entry_later(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil), 1));
        apply(entry_first(128 + truncating_remainder(c, 64), List<Integer>::Nil));
        close();
    }
}

theorem utf8_4(c: Integer) {
    requires 65536 <= c;
    ensures size(utf8(c)) == 4 by {
        have utf8(c) == List<Integer>::Cons(240 + truncating_quotient(c, 262144), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)))) by { have not (c < 128) by { close(); } have not (c < 2048) by { close(); } have not (c < 65536) by { close(); } reveal(utf8(c)); close(); }
        rewrite(utf8(c), List<Integer>::Cons(240 + truncating_quotient(c, 262144), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)))));
        apply(size_nil());
        apply(size_cons(128 + truncating_remainder(c, 64), List<Integer>::Nil));
        apply(size_cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)));
        apply(size_cons(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil))));
        apply(size_cons(240 + truncating_quotient(c, 262144), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)))));
        close();
    }
    ensures entry(utf8(c), 0) == 240 + truncating_quotient(c, 262144) by {
        have utf8(c) == List<Integer>::Cons(240 + truncating_quotient(c, 262144), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)))) by { have not (c < 128) by { close(); } have not (c < 2048) by { close(); } have not (c < 65536) by { close(); } reveal(utf8(c)); close(); }
        rewrite(utf8(c), List<Integer>::Cons(240 + truncating_quotient(c, 262144), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)))));
        apply(entry_first(240 + truncating_quotient(c, 262144), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)))));
        close();
    }
    ensures entry(utf8(c), 1) == 128 + truncating_remainder(truncating_quotient(c, 4096), 64) by {
        have utf8(c) == List<Integer>::Cons(240 + truncating_quotient(c, 262144), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)))) by { have not (c < 128) by { close(); } have not (c < 2048) by { close(); } have not (c < 65536) by { close(); } reveal(utf8(c)); close(); }
        rewrite(utf8(c), List<Integer>::Cons(240 + truncating_quotient(c, 262144), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)))));
        apply(entry_later(240 + truncating_quotient(c, 262144), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil))), 1));
        apply(entry_first(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil))));
        close();
    }
    ensures entry(utf8(c), 2) == 128 + truncating_remainder(truncating_quotient(c, 64), 64) by {
        have utf8(c) == List<Integer>::Cons(240 + truncating_quotient(c, 262144), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)))) by { have not (c < 128) by { close(); } have not (c < 2048) by { close(); } have not (c < 65536) by { close(); } reveal(utf8(c)); close(); }
        rewrite(utf8(c), List<Integer>::Cons(240 + truncating_quotient(c, 262144), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)))));
        apply(entry_later(240 + truncating_quotient(c, 262144), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil))), 2));
        apply(entry_later(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)), 1));
        apply(entry_first(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)));
        close();
    }
    ensures entry(utf8(c), 3) == 128 + truncating_remainder(c, 64) by {
        have utf8(c) == List<Integer>::Cons(240 + truncating_quotient(c, 262144), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)))) by { have not (c < 128) by { close(); } have not (c < 2048) by { close(); } have not (c < 65536) by { close(); } reveal(utf8(c)); close(); }
        rewrite(utf8(c), List<Integer>::Cons(240 + truncating_quotient(c, 262144), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)))));
        apply(entry_later(240 + truncating_quotient(c, 262144), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil))), 3));
        apply(entry_later(128 + truncating_remainder(truncating_quotient(c, 4096), 64), List<Integer>::Cons(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil)), 2));
        apply(entry_later(128 + truncating_remainder(truncating_quotient(c, 64), 64), List<Integer>::Cons(128 + truncating_remainder(c, 64), List<Integer>::Nil), 1));
        apply(entry_first(128 + truncating_remainder(c, 64), List<Integer>::Nil));
        close();
    }
}

theorem utf8_size(c: Integer) {
    ensures 1 <= size(utf8(c)) and size(utf8(c)) <= 4 by {
        if c < 128 {
            apply(utf8_1(c));
            close();
        } else {
            if c < 2048 {
                apply(utf8_2(c));
                close();
            } else {
                if c < 65536 {
                    apply(utf8_3(c));
                    close();
                } else {
                    apply(utf8_4(c));
                    close();
                }
            }
        }
    }
    ensures c < 65536 implies size(utf8(c)) <= 3 by {
        intro() {
        if c < 128 {
            apply(utf8_1(c));
            close();
        } else {
            if c < 2048 {
                apply(utf8_2(c));
                close();
            } else {
                apply(utf8_3(c));
                close();
            }
        }
        }
    }
}

theorem unit_range(text: List<uint8>, p: Integer) {
    ensures 0 <= unit_at(text, p) and unit_at(text, p) <= 65535 by {
        reveal(unit_at(text, p));
        apply(escape_code_range(byte_at(text, p + 2), byte_at(text, p + 3), byte_at(text, p + 4), byte_at(text, p + 5)));
        close();
    }
}

theorem token_closes(text: List<uint8>, p: Integer, n: Integer, stop: Integer) {
    requires closes(text, p, n, stop);
    requires p < stop;
    requires token_ok(text, p, stop);
    ensures closes(text, p + token_length(text, p), n - token_steps(text, p), stop) by {
        if byte_at(text, p) == 92 {
            if byte_at(text, p + 1) == 117 {
                if unit_at(text, p) < 55296 {
                    apply(unit_token(text, p, stop));
                    apply(closes_unicode(text, p, n, stop));
                    rewrite(token_length(text, p), 6);
                    rewrite(token_steps(text, p), 5);
                    close();
                } else {
                    have 55296 <= unit_at(text, p) by { close(); }
                    if 57343 < unit_at(text, p) {
                        apply(unit_token(text, p, stop));
                        apply(closes_unicode(text, p, n, stop));
                        rewrite(token_length(text, p), 6);
                        rewrite(token_steps(text, p), 5);
                        close();
                    } else {
                        have unit_at(text, p) <= 57343 by { close(); }
                        apply(surrogate_token(text, p, stop));
                        have paired(text, p, stop) by { close(); }
                        apply(pair_shape(text, p, stop));
                        apply(closes_unicode(text, p, n, stop));
                        have p + 6 < stop by { close(); }
                        have p + 6 + 1 == p + 7 by { close(); }
                        have byte_at(text, p + 6 + 1) == 117 by { rewrite(p + 6 + 1, p + 7); close(); }
                        apply(closes_unicode(text, p + 6, n - 5, stop));
                        have p + 6 + 6 == p + 12 by { close(); }
                        have n - 5 - 5 == n - 10 by { close(); }
                        have closes(text, p + 12, n - 10, stop) by { rewrite(p + 12, p + 6 + 6); rewrite(n - 10, n - 5 - 5); close(); }
                        rewrite(token_length(text, p), 12);
                        rewrite(token_steps(text, p), 10);
                        close();
                    }
                }
            } else {
                have simple_escape(byte_at(text, p + 1)) by {
                    have byte_at(text, p + 1) != 117 by { close(); }
                    if simple_escape(byte_at(text, p + 1)) { close(); } else {
                        apply(unknown_token(text, p, stop));
                        close();
                    }
                }
                have byte_at(text, p + 1) != 117 by { close(); }
                apply(escape_token(text, p, stop));
                apply(closes_escape(text, p, n, stop));
                rewrite(token_length(text, p), 2);
                rewrite(token_steps(text, p), 1);
                close();
            }
        } else {
            have byte_at(text, p) != 92 by { close(); }
            apply(literal_token(text, p, stop));
            apply(closes_literal(text, p, n, stop));
            rewrite(token_length(text, p), 1);
            rewrite(token_steps(text, p), 1);
            close();
        }
    }
    ensures p + token_length(text, p) <= stop and 1 <= token_length(text, p) by {
        if byte_at(text, p) == 92 {
            if byte_at(text, p + 1) == 117 {
                if unit_at(text, p) < 55296 {
                    apply(unit_token(text, p, stop));
                    apply(closes_unicode(text, p, n, stop));
                    close();
                } else {
                    have 55296 <= unit_at(text, p) by { close(); }
                    if 57343 < unit_at(text, p) {
                        apply(unit_token(text, p, stop));
                        apply(closes_unicode(text, p, n, stop));
                        close();
                    } else {
                        have unit_at(text, p) <= 57343 by { close(); }
                        apply(surrogate_token(text, p, stop));
                        have paired(text, p, stop) by { close(); }
                        apply(pair_shape(text, p, stop));
                        close();
                    }
                }
            } else {
                have simple_escape(byte_at(text, p + 1)) by {
                    have byte_at(text, p + 1) != 117 by { close(); }
                    if simple_escape(byte_at(text, p + 1)) { close(); } else {
                        apply(unknown_token(text, p, stop));
                        close();
                    }
                }
                have byte_at(text, p + 1) != 117 by { close(); }
                apply(escape_token(text, p, stop));
                apply(closes_escape(text, p, n, stop));
                close();
            }
        } else {
            have byte_at(text, p) != 92 by { close(); }
            apply(literal_token(text, p, stop));
            close();
        }
    }
}

theorem token_size(text: List<uint8>, p: Integer, stop: Integer) {
    requires token_ok(text, p, stop);
    ensures 1 <= size(token_bytes(text, p)) and size(token_bytes(text, p)) <= token_steps(text, p) by {
        if byte_at(text, p) == 92 {
            if byte_at(text, p + 1) == 117 {
                if unit_at(text, p) < 55296 {
                    apply(unit_token(text, p, stop));
                    apply(utf8_size(unit_at(text, p)));
                    rewrite(token_bytes(text, p), utf8(unit_at(text, p)));
                    close();
                } else {
                    have 55296 <= unit_at(text, p) by { close(); }
                    if 57343 < unit_at(text, p) {
                        apply(unit_token(text, p, stop));
                        apply(utf8_size(unit_at(text, p)));
                        rewrite(token_bytes(text, p), utf8(unit_at(text, p)));
                        close();
                    } else {
                        have unit_at(text, p) <= 57343 by { close(); }
                        apply(surrogate_token(text, p, stop));
                        have paired(text, p, stop) by { close(); }
                        apply(pair_shape(text, p, stop));
                        apply(utf8_size(pair_code(unit_at(text, p), unit_at(text, p + 6))));
                        rewrite(token_bytes(text, p), utf8(pair_code(unit_at(text, p), unit_at(text, p + 6))));
                        close();
                    }
                }
            } else {
                have simple_escape(byte_at(text, p + 1)) by {
                    have byte_at(text, p + 1) != 117 by { close(); }
                    if simple_escape(byte_at(text, p + 1)) { close(); } else {
                        apply(unknown_token(text, p, stop));
                        close();
                    }
                }
                have byte_at(text, p + 1) != 117 by { close(); }
                apply(escape_token(text, p, stop));
                apply(size_nil());
                apply(size_cons(to_integer(decode_simple(byte_at(text, p + 1))), List<Integer>::Nil));
                rewrite(token_bytes(text, p), List<Integer>::Cons(to_integer(decode_simple(byte_at(text, p + 1))), List<Integer>::Nil));
                close();
            }
        } else {
            have byte_at(text, p) != 92 by { close(); }
            apply(literal_token(text, p, stop));
            apply(size_nil());
            apply(size_cons(to_integer(byte_at(text, p)), List<Integer>::Nil));
            rewrite(token_bytes(text, p), List<Integer>::Cons(to_integer(byte_at(text, p)), List<Integer>::Nil));
            close();
        }
    }
}

theorem after_token(text: List<uint8>, start: uint64, t: Integer, stop: Integer) {
    requires 0 <= t;
    ensures token_start(text, start, to_nat(t + 1)) == token_start(text, start, to_nat(t)) + token_length(text, token_start(text, start, to_nat(t))) by {
        apply(next_nat(t));
        apply(next_token(text, start, to_nat(t), stop));
        rewrite(to_nat(t + 1), Nat::Succ(to_nat(t)));
        close();
    }
    ensures steps_before(text, start, to_nat(t + 1)) == steps_before(text, start, to_nat(t)) + token_steps(text, token_start(text, start, to_nat(t))) by {
        apply(next_nat(t));
        apply(next_token(text, start, to_nat(t), stop));
        rewrite(to_nat(t + 1), Nat::Succ(to_nat(t)));
        close();
    }
    ensures decoded(text, start, to_nat(t + 1)) == list::append(decoded(text, start, to_nat(t)), token_bytes(text, token_start(text, start, to_nat(t)))) by {
        apply(next_nat(t));
        apply(next_token(text, start, to_nat(t), stop));
        rewrite(to_nat(t + 1), Nat::Succ(to_nat(t)));
        close();
    }
    ensures tokens_ok(text, start, to_nat(t), stop) and token_ok(text, token_start(text, start, to_nat(t)), stop) implies tokens_ok(text, start, to_nat(t + 1), stop) by {
        intro() {
        apply(next_nat(t));
        apply(next_token(text, start, to_nat(t), stop));
        rewrite(to_nat(t + 1), Nat::Succ(to_nat(t)));
        close();
        }
    }
}

theorem room_left(size: Integer, used: Integer, total: Integer) {
    requires size <= used;
    ensures 0 <= total - used implies size <= total and used <= total by {
        intro() { close(); }
    }
    ensures 0 < total - used implies size < total and used < total by {
        intro() { close(); }
    }
}

theorem only_byte(j: Integer, w: Integer, size: Integer) {
    requires w <= j and j < w + size;
    requires size == 1;
    ensures j == w and j - w == 0 by {
        have j < w + 1 by { close(); }
        close();
    }
}

theorem sum_order(a: Integer, b: Integer, c: Integer, d: Integer) {
    requires a <= c;
    requires b <= d;
    ensures a + b <= c + d by {
        close();
    }
}

theorem advance_length(text: List<uint8>, p: Integer) {
    ensures to_integer(token_advance(text, p)) == token_length(text, p) and 1 <= token_length(text, p) by {
        if byte_at(text, p) == 92 {
            if byte_at(text, p + 1) == 117 {
                if unit_at(text, p) < 55296 {
                    reveal(token_advance(text, p));
                    reveal(token_length(text, p));
                    close();
                } else {
                    if 57343 < unit_at(text, p) {
                        reveal(token_advance(text, p));
                        reveal(token_length(text, p));
                        close();
                    } else {
                        reveal(token_advance(text, p));
                        reveal(token_length(text, p));
                        close();
                    }
                }
            } else {
                reveal(token_advance(text, p));
                reveal(token_length(text, p));
                close();
            }
        } else {
            reveal(token_advance(text, p));
            reveal(token_length(text, p));
            close();
        }
    }
}

theorem token_offset_value(text: List<uint8>, start: uint64, t: Nat) {
    requires token_start(text, start, t) <= 18446744073709551615;
    ensures to_integer(token_offset(text, start, t)) == token_start(text, start, t) by {
        let ih = induct(t);
        match t {
            Nat::Zero => {
                reveal(token_offset(text, start, Nat::Zero));
                have token_start(text, start, Nat::Zero) == to_integer(start) + 1 by { reveal(token_start(text, start, Nat::Zero)); close(); }
                have to_integer(start) + to_integer(1u64) <= 18446744073709551615 by { close(); }
                apply(integer::uint64_add_to_integer(start, 1u64));
                close();
            }
            Nat::Succ(s) => {
                apply(next_token(text, start, s, 0));
                apply(advance_length(text, token_start(text, start, s)));
                have token_start(text, start, s) <= 18446744073709551615 by { close(); }
                apply(ih(s));
                have token_offset(text, start, Nat::Succ(s)) == token_offset(text, start, s) + token_advance(text, token_start(text, start, s)) by { reveal(token_offset(text, start, Nat::Succ(s))); close(); }
                have to_integer(token_offset(text, start, s)) + to_integer(token_advance(text, token_start(text, start, s))) == token_start(text, start, Nat::Succ(s)) by { close(); }
                apply(integer::uint64_add_to_integer(token_offset(text, start, s), token_advance(text, token_start(text, start, s))));
                rewrite(token_offset(text, start, Nat::Succ(s)), token_offset(text, start, s) + token_advance(text, token_start(text, start, s)));
                close();
            }
        }
    }
}

theorem token_offset_before(text: List<uint8>, start: uint64, t: Nat, stop: uint64) {
    requires token_start(text, start, t) <= to_integer(stop);
    ensures to_integer(token_offset(text, start, t)) == token_start(text, start, t) by {
        have to_integer(stop) <= 18446744073709551615 by { close(); }
        have token_start(text, start, t) <= 18446744073709551615 by { close(); }
        apply(token_offset_value(text, start, t));
        close();
    }
}

theorem still_positive(a: Integer, b: Integer) {
    requires 1 <= a;
    requires 1 <= b;
    ensures 1 <= a + b by {
        close();
    }
}

theorem five_steps(size: Integer, used: Integer, total: Integer) {
    requires size <= used;
    requires 0 <= total - used - 5;
    ensures size + 5 <= total by {
        have used + 5 <= total by { close(); }
        close();
    }
    ensures size + 4 <= total by {
        have used + 5 <= total by { close(); }
        close();
    }
}

theorem nonnegative_cast(d: int64) {
    requires 0i64 <= d;
    ensures to_integer((d as uint64)) == to_integer(d) by { close(); }
}

theorem window_fits(start: uint64, width: uint64, length: uint64) {
    requires to_integer(start) + to_integer(width) <= to_integer(length);
    ensures width <= length - start by {
        have start <= length by { close(); }
        have to_integer(length - start) == to_integer(length) - to_integer(start) by { close(); }
        close();
    }
}

// The second code unit of a pair, by offsets from the first backslash.
theorem second_unit(text: List<uint8>, p: Integer) {
    ensures unit_at(text, p + 6) == escape_code(byte_at(text, p + 8), byte_at(text, p + 9), byte_at(text, p + 10), byte_at(text, p + 11)) by {
        have p + 6 + 2 == p + 8 by { close(); }
        have p + 6 + 3 == p + 9 by { close(); }
        have p + 6 + 4 == p + 10 by { close(); }
        have p + 6 + 5 == p + 11 by { close(); }
        rewrite(p + 8, p + 6 + 2);
        rewrite(p + 9, p + 6 + 3);
        rewrite(p + 10, p + 6 + 4);
        rewrite(p + 11, p + 6 + 5);
        reveal(unit_at(text, p + 6));
        close();
    }
}

theorem steps_left(count: Integer, before: Integer, after: Integer, taken: Integer) {
    requires after == before + taken;
    ensures count - after == count - before - taken by { rewrite(after, before + taken); close(); }
}

theorem measure_step(stop: Integer, p: Integer, width: Integer, now: Integer, was: Integer) {
    requires now == p + width;
    requires was == p;
    requires 1 <= width;
    requires p + width <= stop;
    ensures 0 <= stop - now by { rewrite(now, p + width); close(); }
    ensures stop - now < stop - was by { rewrite(now, p + width); rewrite(was, p); close(); }
}

theorem not_paired(text: List<uint8>, p: Integer, stop: Integer) {
    requires not paired(text, p, stop);
    requires unit_at(text, p) <= 56319;
    requires p + 12 <= stop;
    ensures not (byte_at(text, p + 6) == 92 and byte_at(text, p + 7) == 117 and 56320 <= unit_at(text, p + 6) and unit_at(text, p + 6) <= 57343) by {
        if byte_at(text, p + 6) == 92 and byte_at(text, p + 7) == 117 and 56320 <= unit_at(text, p + 6) and unit_at(text, p + 6) <= 57343 {
            have not (56319 < unit_at(text, p)) by { close(); }
            have not (stop < p + 12) by { close(); }
            have not (unit_at(text, p + 6) < 56320) by { close(); }
            have paired(text, p, stop) by { reveal(paired(text, p, stop)); close(); }
            have false by { close(); }
            close();
        } else { close(); }
    }
}

theorem pair_code_range(v: Integer, w: Integer) {
    requires 55296 <= v and v <= 56319;
    requires 56320 <= w and w <= 57343;
    ensures 65536 <= pair_code(v, w) and pair_code(v, w) <= 1114111 by {
        reveal(pair_code(v, w));
        close();
    }
}


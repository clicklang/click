// RFC 3629. The four exceptional lead bytes restrict the second byte to
// exclude overlong encodings, surrogates and values above U+10FFFF.
predicate continuation(b: uint8) {
    128u8 <= b and b <= 191u8
}

predicate multibyte(data: uint8[], a: uint64, b: uint64) {
    a < b and
    ((b - a == 2u64 and 194u8 <= data[a] and data[a] <= 223u8) or
     (b - a == 3u64 and 224u8 <= data[a] and data[a] <= 239u8) or
     (b - a == 4u64 and 240u8 <= data[a] and data[a] <= 244u8)) and
    (data[a] == 224u8 implies 160u8 <= data[a + 1u64]) and
    (data[a] == 237u8 implies data[a + 1u64] <= 159u8) and
    (data[a] == 240u8 implies 144u8 <= data[a + 1u64]) and
    (data[a] == 244u8 implies data[a + 1u64] <= 143u8) and
    forall (j: uint64) { a < j and j < b implies utf8::continuation(data[j]) }
}

// Each non-ASCII byte belongs to a complete scalar in the range. Distinct
// encodings cannot overlap because a lead byte cannot be a continuation.
predicate valid_range(data: uint8[], lo: uint64, hi: uint64) {
    lo <= hi and forall (i: uint64) {
        lo <= i and i < hi and 128u8 <= data[i] implies
        exists (a: uint64, b: uint64) {
            lo <= a and a <= i and i < b and b <= hi and utf8::multibyte(data, a, b)
        }
    }
}

predicate valid(data: uint8[], len: uint64) {
    utf8::valid_range(data, 0u64, len)
}

predicate ascii(data: uint8[], len: uint64) {
    forall (i: uint64) { i < len implies data[i] < 128u8 }
}

predicate boundary(data: uint8[], len: uint64, i: uint64) {
    i <= len and (i == 0u64 or i == len or not utf8::continuation(data[i]))
}

theorem ascii_valid(data: uint8[], len: uint64) {
    requires utf8::ascii(data, len);
    ensures utf8::valid(data, len) by {
        reveal(utf8::ascii(data, len));
        reveal(utf8::valid(data, len));
        reveal(utf8::valid_range(data, 0u64, len));
        have forall (i: uint64) {
            0u64 <= i and i < len and 128u8 <= data[i] implies
            exists (a: uint64, b: uint64) {
                0u64 <= a and a <= i and i < b and b <= len and utf8::multibyte(data, a, b)
            }
        } by {
            intro(i) { intro() {
                instantiate(forall (j: uint64) { j < len implies data[j] < 128u8 }, i);
                close();
            } }
        }
        close();
    }
}

theorem empty(data: uint8[]) {
    ensures utf8::valid(data, 0u64) by {
        reveal(utf8::ascii(data, 0u64));
        have utf8::ascii(data, 0u64) by { close(); }
        apply(utf8::ascii_valid(data, 0u64));
    }
}

theorem endpoints(data: uint8[], len: uint64) {
    ensures utf8::boundary(data, len, 0u64) by {
        reveal(utf8::boundary(data, len, 0u64));
        close();
    }
    ensures utf8::boundary(data, len, len) by {
        reveal(utf8::boundary(data, len, len));
        close();
    }
}

theorem cover(data: uint8[], lo: uint64, hi: uint64, i: uint64) {
    requires utf8::valid_range(data, lo, hi);
    requires lo <= i;
    requires i < hi;
    requires 128u8 <= data[i];
    ensures exists (a: uint64, b: uint64) {
        lo <= a and a <= i and i < b and b <= hi and utf8::multibyte(data, a, b)
    } by {
        reveal(utf8::valid_range(data, lo, hi));
        instantiate(forall (i: uint64) {
            lo <= i and i < hi and 128u8 <= data[i] implies
            exists (a: uint64, b: uint64) {
                lo <= a and a <= i and i < b and b <= hi and utf8::multibyte(data, a, b)
            }
        }, i);
        close();
    }
}

theorem single(data: uint8[], lo: uint64, hi: uint64) {
    requires utf8::multibyte(data, lo, hi);
    ensures utf8::valid_range(data, lo, hi) by {
        reveal(utf8::valid_range(data, lo, hi));
        have forall (i: uint64) {
            lo <= i and i < hi and 128u8 <= data[i] implies
            exists (a: uint64, b: uint64) {
                lo <= a and a <= i and i < b and b <= hi and utf8::multibyte(data, a, b)
            }
        } by {
            intro(i) { intro() {
                witness(lo, hi);
                close();
            } }
        }
        reveal(utf8::multibyte(data, lo, hi));
        have lo <= hi by { close(); }
        close();
    }
}

theorem interior(data: uint8[], a: uint64, b: uint64, i: uint64) {
    requires utf8::multibyte(data, a, b);
    requires a < i;
    requires i < b;
    ensures utf8::continuation(data[i]) by {
        reveal(utf8::multibyte(data, a, b));
        instantiate(forall (j: uint64) { a < j and j < b implies utf8::continuation(data[j]) }, i);
        close();
    }
}

theorem ascii_boundaries(data: uint8[], len: uint64, i: uint64) {
    requires utf8::valid(data, len);
    requires i < len;
    requires data[i] < 128u8;
    ensures utf8::boundary(data, len, i) by {
        reveal(utf8::boundary(data, len, i));
        reveal(utf8::continuation(data[i]));
        if utf8::continuation(data[i]) { have 128u8 <= data[i]; close(); } else { close(); }
    }
    ensures utf8::boundary(data, len, i + 1u64) by {
        reveal(utf8::boundary(data, len, i + 1u64));
        apply(click::integer::uint64_add_one_le_of_lt(i, len));
        apply(click::integer::add_one_le_of_lt(to_integer(i), to_integer(len)));
        apply(click::integer::le_trans(to_integer(i) + 1, to_integer(len), 18446744073709551615));
        apply(click::integer::uint64_add_to_integer(i, 1u64));
        if ((i + 1u64) as uint64) < len and utf8::continuation(data[i + 1u64]) {
            reveal(utf8::valid(data, len));
            reveal(utf8::continuation(data[i + 1u64]));
            apply(utf8::cover(data, 0u64, len, i + 1u64));
            let (a, b) = obtain(exists (a: uint64, b: uint64) {
                0u64 <= a and a <= ((i + 1u64) as uint64) and
                ((i + 1u64) as uint64) < b and b <= len and utf8::multibyte(data, a, b)
            });
            reveal(utf8::multibyte(data, a, b));
            // A lead byte cannot be the ASCII byte or its continuation neighbor.
            have 194u8 <= data[a] by {
                cases {
                    b - a == 2u64 and 194u8 <= data[a] and data[a] <= 223u8 => { close(); }
                    b - a == 3u64 and 224u8 <= data[a] and data[a] <= 239u8 => {
                        apply(click::integer::le_trans(194, 224, to_integer(data[a])));
                        close();
                    }
                    b - a == 4u64 and 240u8 <= data[a] and data[a] <= 244u8 => {
                        apply(click::integer::le_trans(194, 240, to_integer(data[a])));
                        close();
                    }
                }
            }
            have data[i + 1u64] <= 191u8;
            have a != ((i + 1u64) as uint64) by {
                if a == ((i + 1u64) as uint64) {
                    have data[a] <= 191u8 by { rewrite(a, ((i + 1u64) as uint64)); close(); }
                    apply(click::integer::le_trans(194, to_integer(data[a]), 191));
                    close();
                } else { close(); }
            }
            have a != i by {
                if a == i {
                    have data[a] < 128u8 by { rewrite(a, i); close(); }
                    apply(click::integer::le_of_lt(to_integer(data[a]), 128));
                    apply(click::integer::le_trans(194, to_integer(data[a]), 128));
                    close();
                } else { close(); }
            }
            // The multibyte sequence would have to start before i and include i.
            apply(click::integer::lt_of_le_of_ne(to_integer(a), to_integer(i + 1u64)));
            have to_integer(a) <= to_integer(i) by {
                have to_integer(a) < to_integer(i) + 1 by {
                    rewrite(to_integer(i) + 1, to_integer(i + 1u64));
                    close();
                }
                apply(click::integer::le_sub_one_of_lt(to_integer(a), to_integer(i) + 1));
                have (to_integer(i) + 1) - 1 == to_integer(i) by { close(); }
                close();
            }
            apply(click::integer::lt_of_le_of_ne(to_integer(a), to_integer(i)));
            have i < b by {
                apply(click::integer::le_of_lt(to_integer(i + 1u64), to_integer(b)));
                apply(click::integer::lt_of_add_one_le(to_integer(i), to_integer(b)));
            }
            apply(utf8::interior(data, a, b, i));
            reveal(utf8::continuation(data[i]));
            close();
        } else {
            if ((i + 1u64) as uint64) == len { close(); } else {
                apply(click::integer::lt_of_le_of_ne(to_integer(i + 1u64), to_integer(len)));
                have not utf8::continuation(data[i + 1u64]);
                close();
            }
        }
    }
}

theorem slice(data: uint8[], len: uint64, lo: uint64, hi: uint64) {
    requires utf8::valid(data, len);
    requires lo <= hi;
    requires utf8::boundary(data, len, lo);
    requires utf8::boundary(data, len, hi);
    ensures utf8::valid_range(data, lo, hi) by {
        reveal(utf8::valid(data, len));
        reveal(utf8::boundary(data, len, lo));
        reveal(utf8::boundary(data, len, hi));
        reveal(utf8::valid_range(data, lo, hi));
        have forall (i: uint64) {
            lo <= i and i < hi and 128u8 <= data[i] implies
            exists (a: uint64, b: uint64) {
                lo <= a and a <= i and i < b and b <= hi and utf8::multibyte(data, a, b)
            }
        } by {
            intro(i) { intro() {
                have i < len by { close(); }
                apply(utf8::cover(data, 0u64, len, i));
                let (a, b) = obtain(exists (a: uint64, b: uint64) {
                    0u64 <= a and a <= i and i < b and b <= len and utf8::multibyte(data, a, b)
                });
                have lo <= a by {
                    if a < lo {
                        cases {
                            lo == 0u64 => { rewrite(lo, 0u64); close(); }
                            lo == len => {
                                have i < lo by { rewrite(lo, len); close(); }
                                close();
                            }
                            not utf8::continuation(data[lo]) => {
                                apply(utf8::interior(data, a, b, lo));
                                close();
                            }
                        }
                    } else { close(); }
                }
                have b <= hi by {
                    if hi < b {
                        cases {
                            hi == 0u64 => {
                                have hi <= i by { rewrite(hi, 0u64); close(); }
                                close();
                            }
                            hi == len => { rewrite(hi, len); close(); }
                            not utf8::continuation(data[hi]) => {
                                apply(utf8::interior(data, a, b, hi));
                                close();
                            }
                        }
                    } else { close(); }
                }
                witness(a, b);
                close();
            } }
        }
        close();
    }
}

theorem concat(data: uint8[], lo: uint64, mid: uint64, hi: uint64) {
    requires utf8::valid_range(data, lo, mid);
    requires utf8::valid_range(data, mid, hi);
    ensures utf8::valid_range(data, lo, hi) by {
        reveal(utf8::valid_range(data, lo, mid));
        reveal(utf8::valid_range(data, mid, hi));
        reveal(utf8::valid_range(data, lo, hi));
        have forall (i: uint64) {
            lo <= i and i < hi and 128u8 <= data[i] implies
            exists (a: uint64, b: uint64) {
                lo <= a and a <= i and i < b and b <= hi and utf8::multibyte(data, a, b)
            }
        } by {
            intro(i) { intro() {
                if i < mid {
                    apply(utf8::cover(data, lo, mid, i));
                    let (a, b) = obtain(exists (a: uint64, b: uint64) {
                        lo <= a and a <= i and i < b and b <= mid and utf8::multibyte(data, a, b)
                    });
                    witness(a, b);
                    close();
                } else {
                    apply(utf8::cover(data, mid, hi, i));
                    let (a, b) = obtain(exists (a: uint64, b: uint64) {
                        mid <= a and a <= i and i < b and b <= hi and utf8::multibyte(data, a, b)
                    });
                    witness(a, b);
                    close();
                }
            } }
        }
        close();
    }
}

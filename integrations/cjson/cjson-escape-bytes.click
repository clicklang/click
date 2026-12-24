// JSON's eight one-character escape selectors, including slash.
function simple_escape(c: uint8) -> Bool {
    c == 98 or c == 102 or c == 110 or c == 114 or c == 116 or
    c == 34 or c == 92 or c == 47
}

function decode_simple(c: uint8) -> uint8 {
    if c == 98 { 8u8 } else {
        if c == 102 { 12u8 } else {
            if c == 110 { 10u8 } else {
                if c == 114 { 13u8 } else {
                    if c == 116 { 9u8 } else { c }
                }
            }
        }
    }
}

// The short JSON escape for each of the five controls, quote, backslash
// and optional escaped slash. The caller supplies the leading backslash.
function encode_simple(c: uint8) -> uint8 {
    if c == 8 { 98u8 } else {
        if c == 12 { 102u8 } else {
            if c == 10 { 110u8 } else {
                if c == 13 { 114u8 } else {
                    if c == 9 { 116u8 } else { c }
                }
            }
        }
    }
}

// This is a statement about the byte mapping used by the parser contract.
// The C printer may also emit '/' literally.
theorem simple_escape_round_trip(c: uint8) {
    requires c == 8 or c == 12 or c == 10 or c == 13 or c == 9 or
        c == 34 or c == 92 or c == 47;
    ensures simple_escape(encode_simple(c)) and decode_simple(encode_simple(c)) == c by {
        reveal(encode_simple(c));
        reveal(simple_escape(encode_simple(c)));
        reveal(decode_simple(encode_simple(c)));
        if c == 8 { have encode_simple(c) == 98u8 by { close(); } close(); } else {
            if c == 12 { have encode_simple(c) == 102u8 by { close(); } close(); } else {
                if c == 10 { have encode_simple(c) == 110u8 by { close(); } close(); } else {
                    if c == 13 { have encode_simple(c) == 114u8 by { close(); } close(); } else {
                        if c == 9 { have encode_simple(c) == 116u8 by { close(); } close(); } else {
                            if c == 34 { have encode_simple(c) == 34u8 by { close(); } close(); } else {
                                if c == 92 { have encode_simple(c) == 92u8 by { close(); } close(); } else {
                                    if c == 47 { have encode_simple(c) == 47u8 by { close(); } close(); } else {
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

theorem simple_escape_choices(c: uint8) {
    requires simple_escape(c);
    ensures c == 98 or c == 102 or c == 110 or c == 114 or c == 116 or c == 34 or c == 92 or c == 47 by {
        reveal(simple_escape(c));
        if c == 98 { close(); } else {
            if c == 102 { close(); } else {
                if c == 110 { close(); } else {
                    if c == 114 { close(); } else {
                        if c == 116 { close(); } else {
                            if c == 34 { close(); } else {
                                if c == 92 { close(); } else {
                                    if c == 47 { close(); } else {
                                        have not simple_escape(c) by { close(); } close();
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

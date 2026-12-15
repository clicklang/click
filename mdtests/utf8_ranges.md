# UTF-8 ranges and code point boundaries

The four bytes F4 8F BF BF encode U+10FFFF. Raising the second byte
takes the value outside Unicode. E0 and ED have distinct lower and upper
limits to prevent overlong encodings and UTF-16 surrogate code points.

```click
import click::utf8;

theorem ascii_input(data: uint8[], len: uint64) {
    requires utf8::ascii(data, len);
    ensures utf8::valid(data, len) by { apply(utf8::ascii_valid(data, len)); }
    ensures utf8::valid(data, 0u64) by { apply(utf8::empty(data)); }
}

theorem delimiter(data: uint8[], len: uint64, i: uint64) {
    requires utf8::valid(data, len);
    requires i < len;
    requires data[i] == 58u8;
    ensures utf8::boundary(data, len, i) and utf8::boundary(data, len, i + 1u64) by {
        apply(utf8::ascii_boundaries(data, len, i));
        close();
    }
}

theorem split_join(data: uint8[], len: uint64, cut: uint64) {
    requires utf8::valid(data, len);
    requires utf8::boundary(data, len, cut);
    ensures utf8::valid_range(data, 0u64, len) by {
        reveal(utf8::boundary(data, len, cut));
        apply(utf8::endpoints(data, len));
        apply(utf8::slice(data, len, 0u64, cut));
        apply(utf8::slice(data, len, cut, len));
        apply(utf8::concat(data, 0u64, cut, len));
    }
}

theorem inside(data: uint8[], end: uint64) {
    requires utf8::multibyte(data, 0u64, end);
    requires 1u64 < end;
    ensures utf8::continuation(data[1u64]) by {
        apply(utf8::interior(data, 0u64, end, 1u64));
    }
}

theorem overlong(data: uint8[]) {
    requires data[0u64] == 224u8;
    requires data[1u64] < 160u8;
    ensures not utf8::multibyte(data, 0u64, 3u64) by {
        reveal(utf8::multibyte(data, 0u64, 3u64));
        if utf8::multibyte(data, 0u64, 3u64) { close(); } else { close(); }
    }
}

theorem surrogate(data: uint8[]) {
    requires data[0u64] == 237u8;
    requires 159u8 < data[1u64];
    ensures not utf8::multibyte(data, 0u64, 3u64) by {
        reveal(utf8::multibyte(data, 0u64, 3u64));
        if utf8::multibyte(data, 0u64, 3u64) { close(); } else { close(); }
    }
}

theorem upper_limit(data: uint8[]) {
    requires data[0u64] == 244u8;
    requires data[1u64] == 143u8;
    requires data[2u64] == 191u8;
    requires data[3u64] == 191u8;
    ensures utf8::valid(data, 4u64) by {
        reveal(utf8::valid(data, 4u64));
        have utf8::multibyte(data, 0u64, 4u64) by {
            reveal(utf8::multibyte(data, 0u64, 4u64));
            have forall (j: uint64) { 0u64 < j and j < 4u64 implies utf8::continuation(data[j]) } by {
                intro(j) { intro() {
                    reveal(utf8::continuation(data[j]));
                    if j == 1u64 { close(); } else {
                        if j == 2u64 { close(); } else {
                            have j == 3u64 by { close(); }
                            close();
                        }
                    }
                } }
            }
            close();
        }
        apply(utf8::single(data, 0u64, 4u64));
        close();
    }
    ensures not utf8::boundary(data, 4u64, 1u64) by {
        reveal(utf8::boundary(data, 4u64, 1u64));
        reveal(utf8::continuation(data[1u64]));
        have utf8::continuation(data[1u64]) by { close(); }
        if utf8::boundary(data, 4u64, 1u64) { close(); } else { close(); }
    }
}

theorem too_large(data: uint8[]) {
    requires data[0u64] == 244u8;
    requires 143u8 < data[1u64];
    ensures not utf8::valid(data, 4u64) by {
        if utf8::valid(data, 4u64) {
            reveal(utf8::valid(data, 4u64));
            apply(utf8::cover(data, 0u64, 4u64, 0u64));
            let (a, b) = obtain(exists (a: uint64, b: uint64) {
                0u64 <= a and a <= 0u64 and 0u64 < b and b <= 4u64 and utf8::multibyte(data, a, b)
            });
            have a == 0u64 by { close(); }
            have data[a] == 244u8 by { close(); }
            have 143u8 < data[a + 1u64] by { close(); }
            reveal(utf8::multibyte(data, a, b));
            have data[a + 1u64] <= 143u8 by { close(); }
            have false by { close(); }
            close();
        } else { close(); }
    }
}

theorem lone_byte(data: uint8[]) {
    requires 128u8 <= data[0u64];
    ensures not utf8::valid(data, 1u64) by {
        if utf8::valid(data, 1u64) {
            reveal(utf8::valid(data, 1u64));
            apply(utf8::cover(data, 0u64, 1u64, 0u64));
            let (a, b) = obtain(exists (a: uint64, b: uint64) {
                0u64 <= a and a <= 0u64 and 0u64 < b and b <= 1u64 and utf8::multibyte(data, a, b)
            });
            have a == 0u64 by { close(); }
            have b == 1u64 by { close(); }
            have b - a == 1u64 by { close(); }
            have b - a != 2u64 by { close(); }
            have b - a != 3u64 by { close(); }
            have b - a != 4u64 by { close(); }
            reveal(utf8::multibyte(data, a, b));
            close();
        } else { close(); }
    }
}

```

```expect
pass
```

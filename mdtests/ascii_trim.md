# ASCII trimming preserves the interior and UTF-8 boundaries

Every non-whitespace byte remains inside the returned range. A single
contiguous slice therefore also keeps all spaces between those bytes.
For a nonempty result neither endpoint byte is whitespace.

When the left cut moves past the start, the preceding byte is ASCII.
When the right cut moves before the end, the following byte is ASCII.
Apply the two sides of the ASCII boundary theorem to those bytes.

```click
import click::bytes;
import click::utf8;
import click::rust::str;

theorem trim_len(s: Str, trimmed: Str) {
    requires str::trimmed_ascii(s, trimmed);
    ensures str::len(trimmed) <= str::len(s) by {
        reveal(str::trimmed_ascii(s, trimmed));
        let (lo, hi) = obtain(exists (lo: uint64, hi: uint64) {
            lo <= hi and hi <= str::len(s) and
            bytes::ascii_trim(str::as_ptr(s), str::len(s), lo, hi) and
            str::len(trimmed) == hi - lo and str::as_ptr(trimmed) == str::as_ptr(s) + lo
        });
        close();
    }
}

theorem keep_interior(data: uint8[], len: uint64, lo: uint64, hi: uint64, i: uint64) {
    requires bytes::ascii_trim(data, len, lo, hi);
    requires i < len;
    requires not bytes::ascii_whitespace(data[i]);
    ensures lo <= i and i < hi by {
        reveal(bytes::ascii_trim(data, len, lo, hi));
        instantiate(forall (k: uint64) { k < lo implies bytes::ascii_whitespace(data[k]) }, i);
        instantiate(forall (k: uint64) { hi <= k and k < len implies bytes::ascii_whitespace(data[k]) }, i);
        if i < lo { have bytes::ascii_whitespace(data[i]); close(); } else {
            if hi <= i { have bytes::ascii_whitespace(data[i]); close(); } else { close(); }
        }
    }
}

theorem clean_edges(data: uint8[], len: uint64, lo: uint64, hi: uint64) {
    requires bytes::ascii_trim(data, len, lo, hi);
    requires lo < hi;
    ensures not bytes::ascii_whitespace(data[lo]) and not bytes::ascii_whitespace(data[hi - 1u64]) by {
        reveal(bytes::ascii_trim(data, len, lo, hi));
        have lo != hi;
        close();
    }
}

theorem all_space(data: uint8[], len: uint64, lo: uint64, hi: uint64) {
    requires bytes::ascii_trim(data, len, lo, hi);
    requires forall (i: uint64) { i < len implies bytes::ascii_whitespace(data[i]) };
    ensures lo == hi by {
        reveal(bytes::ascii_trim(data, len, lo, hi));
        if lo < hi {
            have lo < len;
            instantiate(forall (i: uint64) { i < len implies bytes::ascii_whitespace(data[i]) }, lo);
            have bytes::ascii_whitespace(data[lo]);
            have lo != hi;
            have not bytes::ascii_whitespace(data[lo]);
            close();
        } else { close(); }
    }
}

theorem trim_edges(data: uint8[], len: uint64, lo: uint64, hi: uint64) {
    requires utf8::valid(data, len);
    requires bytes::ascii_trim(data, len, lo, hi);
    ensures utf8::boundary(data, len, lo) by {
        reveal(bytes::ascii_trim(data, len, lo, hi));
        if lo == 0u64 {
            reveal(utf8::boundary(data, len, lo));
            close();
        } else {
            have ((lo - 1u64) as uint64) < lo;
            instantiate(forall (i: uint64) { i < lo implies bytes::ascii_whitespace(data[i]) }, lo - 1u64);
            have bytes::ascii_whitespace(data[lo - 1u64]);
            reveal(bytes::ascii_whitespace(data[lo - 1u64]));
            have data[lo - 1u64] < 128u8;
            apply(utf8::ascii_boundaries(data, len, lo - 1u64));
            have lo == ((lo - 1u64 + 1u64) as uint64);
            reveal(utf8::boundary(data, len, lo));
            if lo == len { close(); } else {
                reveal(utf8::boundary(data, len, lo - 1u64 + 1u64));
                have ((lo - 1u64 + 1u64) as uint64) != 0u64;
                have ((lo - 1u64 + 1u64) as uint64) != len;
                have not utf8::continuation(data[lo - 1u64 + 1u64]);
                have data[lo] == data[lo - 1u64 + 1u64] by {
                    rewrite(lo, ((lo - 1u64 + 1u64) as uint64));
                    close();
                }
                reveal(utf8::continuation(data[lo]));
                reveal(utf8::continuation(data[lo - 1u64 + 1u64]));
                if utf8::continuation(data[lo]) {
                    have 128u8 <= data[lo - 1u64 + 1u64] and data[lo - 1u64 + 1u64] <= 191u8 by {
                        rewrite(data[lo - 1u64 + 1u64], data[lo]);
                        close();
                    }
                    have utf8::continuation(data[lo - 1u64 + 1u64]);
                    close();
                } else { close(); }
            }
        }
    }
    ensures utf8::boundary(data, len, hi) by {
        reveal(bytes::ascii_trim(data, len, lo, hi));
        if hi == len {
            reveal(utf8::boundary(data, len, hi));
            close();
        } else {
            have hi < len;
            instantiate(forall (i: uint64) { hi <= i and i < len implies bytes::ascii_whitespace(data[i]) }, hi);
            have bytes::ascii_whitespace(data[hi]);
            reveal(bytes::ascii_whitespace(data[hi]));
            have data[hi] < 128u8;
            apply(utf8::ascii_boundaries(data, len, hi));
            close();
        }
    }
}

theorem trimmed_utf8(data: uint8[], len: uint64, lo: uint64, hi: uint64) {
    requires utf8::valid(data, len);
    requires bytes::ascii_trim(data, len, lo, hi);
    ensures utf8::valid_range(data, lo, hi) by {
        reveal(bytes::ascii_trim(data, len, lo, hi));
        apply(trim_edges(data, len, lo, hi));
        apply(utf8::slice(data, len, lo, hi));
    }
}
```

```expect
pass
```

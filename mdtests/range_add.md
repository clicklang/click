# One checked addition at both signed endpoints, on overflow and at the unsigned limit

```click
import click::range;

theorem minimum() {
    let x: int8 = -127;
    let y: int8 = -1;
    ensures range::checked_add(x, y) == Option<int8>::Some(to_int8(-128)) by {
        reveal(IntRange::lo<int8>());
        reveal(IntRange::hi<int8>());
        apply(range::exact_add(x, y));
        have to_integer(range::saturating_add(x, y)) == -128;
        have range::saturating_add(x, y) == to_int8(-128);
        close();
    }
}

theorem maximum() {
    let x: int8 = 126;
    let y: int8 = 1;
    ensures range::checked_add(x, y) == Option<int8>::Some(to_int8(127)) by {
        reveal(IntRange::lo<int8>());
        reveal(IntRange::hi<int8>());
        apply(range::exact_add(x, y));
        have to_integer(range::saturating_add(x, y)) == 127;
        have range::saturating_add(x, y) == to_int8(127);
        close();
    }
}

theorem below() {
    let x: int8 = -128;
    let y: int8 = -1;
    ensures range::checked_add(x, y) == Option<int8>::None by {
        reveal(IntRange::lo<int8>());
        reveal(IntRange::hi<int8>());
        apply(range::outside(x, y));
        close();
    }
    ensures range::saturating_add(x, y) == to_int8(-128) by {
        reveal(IntRange::lo<int8>());
        reveal(IntRange::hi<int8>());
        apply(range::saturating_read(x, y));
        have IntRange::value(x) + IntRange::value(y) == -129;
        have int_range::clip(IntRange::value(x) + IntRange::value(y), IntRange::lo<int8>(), IntRange::hi<int8>()) == -128 by {
            rewrite(IntRange::value(x) + IntRange::value(y), (-129 : Integer));
            rewrite(IntRange::lo<int8>(), (-128 : Integer));
            rewrite(IntRange::hi<int8>(), (127 : Integer));
            reveal(int_range::clip(-129, -128, 127));
            have int_range::clip(-129, -128, 127) == -128;
            close();
        }
        have to_integer(range::saturating_add(x, y)) == -128;
        close();
    }
    ensures range::wrapping_add(x, y) == to_int8(127) by {
        reveal(IntRange::lo<int8>());
        reveal(IntRange::hi<int8>());
        reveal(range::wrapping_add(x, y));
        apply(range::rotate_read(x, IntRange::value(y)));
        have IntRange::hi<int8>() - IntRange::lo<int8>() + 1 == 256;
        have IntRange::value(x) - IntRange::lo<int8>() + IntRange::value(y) == -1;
        have range::mod_euclid(IntRange::value(x) - IntRange::lo<int8>() + IntRange::value(y),
            IntRange::hi<int8>() - IntRange::lo<int8>() + 1) == range::mod_euclid(-1, 256);
        reveal(range::mod_euclid(-1, 256));
        have range::mod_euclid(-1, 256) == 255;
        have to_integer(range::rotate(x, IntRange::value(y))) == IntRange::lo<int8>() + range::mod_euclid(-1, 256) by {
            rewrite(range::mod_euclid(-1, 256), range::mod_euclid(IntRange::value(x) - IntRange::lo<int8>() + IntRange::value(y),
                IntRange::hi<int8>() - IntRange::lo<int8>() + 1));
            close();
        }
        have to_integer(range::rotate(x, IntRange::value(y))) == 127 by {
            rewrite(to_integer(range::rotate(x, IntRange::value(y))), IntRange::lo<int8>() + range::mod_euclid(-1, 256));
            rewrite(IntRange::lo<int8>(), (-128 : Integer));
            rewrite(range::mod_euclid(-1, 256), (255 : Integer));
            close();
        }
        have to_integer(range::wrapping_add(x, y)) == 127 by {
            rewrite(range::wrapping_add(x, y), range::rotate(x, IntRange::value(y)));
            close();
        }
        close();
    }
}

theorem above() {
    let x: int8 = 127;
    let y: int8 = 1;
    ensures range::checked_add(x, y) == Option<int8>::None by {
        reveal(IntRange::lo<int8>());
        reveal(IntRange::hi<int8>());
        apply(range::outside(x, y));
        close();
    }
    ensures range::saturating_add(x, y) == to_int8(127) by {
        reveal(IntRange::lo<int8>());
        reveal(IntRange::hi<int8>());
        apply(range::saturating_read(x, y));
        have IntRange::value(x) + IntRange::value(y) == 128;
        have int_range::clip(IntRange::value(x) + IntRange::value(y), IntRange::lo<int8>(), IntRange::hi<int8>()) == 127 by {
            rewrite(IntRange::value(x) + IntRange::value(y), (128 : Integer));
            rewrite(IntRange::lo<int8>(), (-128 : Integer));
            rewrite(IntRange::hi<int8>(), (127 : Integer));
            reveal(int_range::clip(128, -128, 127));
            have int_range::clip(128, -128, 127) == 127;
            close();
        }
        have to_integer(range::saturating_add(x, y)) == 127;
        close();
    }
    ensures range::wrapping_add(x, y) == to_int8(-128) by {
        reveal(IntRange::lo<int8>());
        reveal(IntRange::hi<int8>());
        reveal(range::wrapping_add(x, y));
        apply(range::rotate_read(x, IntRange::value(y)));
        have IntRange::hi<int8>() - IntRange::lo<int8>() + 1 == 256;
        have IntRange::value(x) - IntRange::lo<int8>() + IntRange::value(y) == 256;
        have range::mod_euclid(IntRange::value(x) - IntRange::lo<int8>() + IntRange::value(y),
            IntRange::hi<int8>() - IntRange::lo<int8>() + 1) == range::mod_euclid(256, 256);
        reveal(range::mod_euclid(256, 256));
        have range::mod_euclid(256, 256) == 0;
        have to_integer(range::rotate(x, IntRange::value(y))) == IntRange::lo<int8>() + range::mod_euclid(256, 256) by {
            rewrite(range::mod_euclid(256, 256), range::mod_euclid(IntRange::value(x) - IntRange::lo<int8>() + IntRange::value(y),
                IntRange::hi<int8>() - IntRange::lo<int8>() + 1));
            close();
        }
        have to_integer(range::rotate(x, IntRange::value(y))) == -128 by {
            rewrite(to_integer(range::rotate(x, IntRange::value(y))), IntRange::lo<int8>() + range::mod_euclid(256, 256));
            rewrite(IntRange::lo<int8>(), (-128 : Integer));
            rewrite(range::mod_euclid(256, 256), (0 : Integer));
            close();
        }
        have to_integer(range::wrapping_add(x, y)) == -128 by {
            rewrite(range::wrapping_add(x, y), range::rotate(x, IntRange::value(y)));
            close();
        }
        close();
    }
}

theorem last_byte() {
    let x: uint8 = 254;
    let y: uint8 = 1;
    ensures range::checked_add(x, y) == Option<uint8>::Some(to_uint8(255)) by {
        reveal(IntRange::lo<uint8>());
        reveal(IntRange::hi<uint8>());
        apply(range::exact_add(x, y));
        have to_integer(range::saturating_add(x, y)) == 255;
        have range::saturating_add(x, y) == to_uint8(255);
        close();
    }
}

theorem after_byte() {
    let x: uint8 = 255;
    let y: uint8 = 1;
    ensures range::checked_add(x, y) == Option<uint8>::None by {
        reveal(IntRange::lo<uint8>());
        reveal(IntRange::hi<uint8>());
        apply(range::outside(x, y));
        close();
    }
    ensures range::saturating_add(x, y) == to_uint8(255) by {
        reveal(IntRange::lo<uint8>());
        reveal(IntRange::hi<uint8>());
        apply(range::saturating_read(x, y));
        have IntRange::value(x) + IntRange::value(y) == 256;
        have int_range::clip(IntRange::value(x) + IntRange::value(y), IntRange::lo<uint8>(), IntRange::hi<uint8>()) == 255 by {
            rewrite(IntRange::value(x) + IntRange::value(y), (256 : Integer));
            rewrite(IntRange::lo<uint8>(), (0 : Integer));
            rewrite(IntRange::hi<uint8>(), (255 : Integer));
            reveal(int_range::clip(256, 0, 255));
            have int_range::clip(256, 0, 255) == 255;
            close();
        }
        have to_integer(range::saturating_add(x, y)) == 255;
        close();
    }
    ensures range::wrapping_add(x, y) == to_uint8(0) by {
        reveal(IntRange::lo<uint8>());
        reveal(IntRange::hi<uint8>());
        reveal(range::wrapping_add(x, y));
        apply(range::rotate_read(x, IntRange::value(y)));
        have IntRange::hi<uint8>() - IntRange::lo<uint8>() + 1 == 256;
        have IntRange::value(x) - IntRange::lo<uint8>() + IntRange::value(y) == 256;
        have range::mod_euclid(IntRange::value(x) - IntRange::lo<uint8>() + IntRange::value(y),
            IntRange::hi<uint8>() - IntRange::lo<uint8>() + 1) == range::mod_euclid(256, 256);
        reveal(range::mod_euclid(256, 256));
        have range::mod_euclid(256, 256) == 0;
        have to_integer(range::rotate(x, IntRange::value(y))) == IntRange::lo<uint8>() + range::mod_euclid(256, 256) by {
            rewrite(range::mod_euclid(256, 256), range::mod_euclid(IntRange::value(x) - IntRange::lo<uint8>() + IntRange::value(y),
                IntRange::hi<uint8>() - IntRange::lo<uint8>() + 1));
            close();
        }
        have to_integer(range::rotate(x, IntRange::value(y))) == 0 by {
            rewrite(to_integer(range::rotate(x, IntRange::value(y))), IntRange::lo<uint8>() + range::mod_euclid(256, 256));
            rewrite(IntRange::lo<uint8>(), (0 : Integer));
            rewrite(range::mod_euclid(256, 256), (0 : Integer));
            close();
        }
        have to_integer(range::wrapping_add(x, y)) == 0 by {
            rewrite(range::wrapping_add(x, y), range::rotate(x, IntRange::value(y)));
            close();
        }
        close();
    }
}
```

```expect
pass
```

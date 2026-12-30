import click::c::string;

// A locale object that `newlocale` or `duplocale` returned and nothing has
// freed or passed on.
abstract resource locale_object(l: struct __locale_struct *);

// A locale object, or nothing for the null locale.
resource locale_or_null(l: struct __locale_struct *) {
    if l != 0 {
        owns locale_object(l);
    }
}

// What `newlocale` leaves of `base`: all of it, if it returned null.
resource base_after(base: struct __locale_struct *, made: struct __locale_struct *) {
    if made == 0 {
        owns locale_or_null(base);
    }
}

// Success takes `base`, which the result may be.
struct __locale_struct *newlocale(int32 category_mask, const uint8* name, struct __locale_struct *base) {
    let n: uint64;
    views string::cstr_at(name, n);
    consumes locale_or_null(base);
    produces locale_or_null(result);
    produces base_after(base, result);
}

struct __locale_struct *duplocale(struct __locale_struct *l) {
    views locale_object(l);
    produces locale_or_null(result);
}

void freelocale(struct __locale_struct *l) {
    consumes locale_object(l);
}

// The result's storage belongs to the library, and a later call may change it.
// This contract gives no access to it.
int8* setlocale(int32 category, const uint8* name) {
    let n: uint64;
    if name != 0 {
        views string::cstr_at(name, n);
    }
}

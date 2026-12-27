# A returned string literal is passed to a callee that views it

`name` returns its literal, which its contract names. The caller passes the pointer on
to a function that reads it, beside a pointer that function writes, and to an `extern`
one. It passes one of two literals the same way.

```c filename=a_returned_string_literal_is_passed_to_a_callee_that_views_it.c
struct entry { const unsigned char *name; int value; };
const unsigned char *name(void) { return (const unsigned char *)"ab"; }
const unsigned char *pick(int c) {
    if (c) { return (const unsigned char *)"ab"; }
    return (const unsigned char *)"ad";
}
int first(const unsigned char *p) { return p[0]; }
void copy(const unsigned char *p, int *out) { *out = p[0]; }
int peek(const unsigned char *p);
int direct(void) { return first(name()); }
int beside(int *out) { const unsigned char *p = name(); copy(p, out); return *out; }
int outside(void) { const unsigned char *p = name(); return peek(p); }
int stored(struct entry *e) { e->name = name(); return first(e->name); }
int either(int c) { return first(pick(c)); }
```

```click
verifying "a_returned_string_literal_is_passed_to_a_callee_that_views_it.c";

const uint8* name() { ensures result == name.string_literal(0) as (const uint8 *); }
const uint8* pick(int32 c) {
    ensures result == pick.string_literal(0) as (const uint8 *)
        or result == pick.string_literal(1) as (const uint8 *);
}
int32 first(const uint8* p) { views p[0..3]; ensures result == p[0]; }
void copy(const uint8* p, int32* out) { views p[0..1]; owns *out; ensures *out == p[0]; }
extern int32 peek(const uint8* p) { views p[0..3]; ensures result == p[0]; }
int32 direct() { ensures result == 97; }
int32 beside(int32* out) { owns *out; ensures result == 97; }
int32 outside() { ensures result == 97; }
int32 stored(struct entry* e) { owns *e; ensures result == 97; }
int32 either(int32 c) { ensures result == 97; } by {
    let { result: r } = step(pick);
    if r == pick.string_literal(0) as (const uint8 *) {
        step_until(function.exit);
        close();
    } else {
        have r == pick.string_literal(1) as (const uint8 *) by close();
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```

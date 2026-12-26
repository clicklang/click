# Pieces joined over a later base cover the whole view

`a` is given the elements below its pointer, so joining over `e - 1` would start
at a negative index. The pieces join over `e - 5` instead, and `v` gets all ten.
`w` views through the pointer that `c` was given, and its piece stays over that.

```c filename=pieces_joined_over_a_later_base_cover_the_whole_view.c
void a(unsigned char *p);
void b(unsigned char *p);
void v(const unsigned char *p);
void c(unsigned long *p);
void w(const unsigned long *p);

void below(unsigned char *o) {
    unsigned char *e = o + 6;
    a(e - 1);
    b(e - 5);
    v(o);
}

void through_the_same_pointer(unsigned long *o) {
    c(o + 3);
    w(o + 3);
}
```

```click
verifying "pieces_joined_over_a_later_base_cover_the_whole_view.c";

extern void a(uint8* p) { owns p[(0 - 2)..0]; }
extern void b(uint8* p) { owns p[4..8]; }
extern void v(const uint8* p) { views p[0..10]; }
extern void c(uint64* p) { owns p[3..4]; }
extern void w(const uint64* p) { views p[3u64..4u64]; }

void below(uint8* o) {
    owns o[0u64..1u64];
    owns o[1u64..10u64];
}

void through_the_same_pointer(uint64* o) {
    owns o[5..7];
    owns o[3..5];
}
```

```expect
pass
```

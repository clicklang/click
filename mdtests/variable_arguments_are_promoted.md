# Variable arguments are promoted

C promotes a variable argument narrower than `int` to `int` (C11
6.5.2.2p6-7). Check each descriptor and its payload, including the two
64-bit ranks through variables, constants and arithmetic, and the
pointee qualifications of both pointer families. Even a null pointer
retains its type. An array can be uninitialized because passing its
address reads no element.
A call with no variable arguments passes `List::Nil`.

```c filename=variable_arguments_are_promoted.c
int kind(int count, ...);

int of_bool(_Bool flag) { return kind(1, flag); }
int of_char(char c) { return kind(1, c); }
int of_short(short s) { return kind(1, s); }
int of_unsigned_char(unsigned char u) { return kind(1, u); }
int of_unsigned(unsigned int u) { return kind(1, u); }
int of_long(long l) { return kind(1, l); }
int of_unsigned_long(unsigned long l) { return kind(1, l); }
int of_long_long(long long l) { return kind(1, l); }
int of_unsigned_long_long(unsigned long long l) { return kind(1, l); }
int of_negated_ll(void) { return kind(1, -7LL); }
int of_ull(void) { return kind(1, 8ULL); }
int of_llu(void) { return kind(1, 9llu); }
int of_hex_ll(void) { return kind(1, 0xffffffffffffffffLL); }
int of_ll_sum(int x) { return kind(1, x + 7LL); }
int of_const_pointer(const char *p) { return kind(1, p); }
int of_pointer(char *p) { return kind(1, p); }
int of_literal(void) { return kind(1, "xyz"); }
int of_array(void) { char a[2]; return kind(1, a); }
int of_int_array(void) { int a[3]; return kind(1, a); }
int of_int_null(void) { return kind(1, (int *)0); }
int of_char_null(void) { return kind(1, (const char *)0); }
int of_const_int(const int *p) { return kind(1, p); }
int of_nothing(void) { return kind(0); }
```

```click
verifying "variable_arguments_are_promoted.c";

function first_kind(args: List<VarArg>) -> int32 {
    match args {
        List::Nil => 4,
        List::Cons(head, tail) => match head {
            VarArg::Arg(kind, payload) => match payload {
                pack<int32>(_) => if kind == CArgType::Int { 0 } else { -1 },
                pack<uint32>(_) => if kind == CArgType::UInt { 1 } else { -1 },
                pack<int64>(_) => if kind == CArgType::Long { 2 } else {
                    if kind == CArgType::LongLong { 6 } else { -1 }
                },
                pack<uint64>(_) => if kind == CArgType::ULong { 3 } else {
                    if kind == CArgType::ULongLong { 7 } else { -1 }
                },
                pack<uint8*>(_) => if kind == CArgType::CharPtr { 5 } else {
                    if kind == CArgType::ConstCharPtr { 8 } else { -1 }
                },
                pack<int32*>(_) => if kind == CArgType::IntPtr { 9 } else {
                    if kind == CArgType::ConstIntPtr { 10 } else { -1 }
                },
                _ => -1,
            },
        },
    }
}

extern int32 kind(int32 count, ...args) {
    ensures result == first_kind(args);
}

int32 of_bool(bool flag) { ensures result == 0; }
int32 of_char(char c) { ensures result == 0; }
int32 of_short(int16 s) { ensures result == 0; }
int32 of_unsigned_char(uint8 u) { ensures result == 0; }
int32 of_unsigned(uint32 u) { ensures result == 1; }
int32 of_long(int64 l) { ensures result == 2; }
int32 of_unsigned_long(uint64 l) { ensures result == 3; }
int32 of_long_long(long long l) { ensures result == 6; }
int32 of_unsigned_long_long(unsigned long long l) { ensures result == 7; }
int32 of_negated_ll() { ensures result == 6; }
int32 of_ull() { ensures result == 7; }
int32 of_llu() { ensures result == 7; }
int32 of_hex_ll() { ensures result == 7; }
int32 of_ll_sum(int32 x) { ensures result == 6; }
int32 of_const_pointer(const char *p) { ensures result == 8; }
int32 of_pointer(char *p) {
    ensures result == 5 by {
        step_until(function.exit);
        have first_kind(List::Cons(VarArg::Arg(CArgType::CharPtr, pack(p as (uint8 *))), List::Nil)) == 5 by { close(); }
        close();
    }
}
int32 of_literal() { ensures result == 5; }
int32 of_array() { ensures result == 5; }
int32 of_int_array() { ensures result == 9; }
int32 of_int_null() { ensures result == 9; }
int32 of_char_null() { ensures result == 8; }
int32 of_const_int(const int32* p) { ensures result == 10; }
int32 of_nothing() { ensures result == 4; }
```

```expect
pass
```

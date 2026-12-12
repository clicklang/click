# Format literals retain their source occurrence

```c filename=literal_format.c
int snprintf(char *buf, unsigned long size, const char *fmt, ...);
const char* formatted(char* out) {
    snprintf(out, 1, "format");
    return "after";
}
```

```click
import click::c::stdio;
target "x86_64-unknown-linux-gnu";
mode "kernel";
verifying "literal_format.c";
const char* formatted(char out[]) {
    owns out[0..1];
    ensures result == formatted.string_literal(1);
} by {
    have formatted.string_literal(0)[0] == 102 by { close(); }
    have formatted.string_literal(0)[1] == 111 by { close(); }
    have formatted.string_literal(0)[2] == 114 by { close(); }
    have formatted.string_literal(0)[3] == 109 by { close(); }
    have formatted.string_literal(0)[4] == 97 by { close(); }
    have formatted.string_literal(0)[5] == 116 by { close(); }
    have stdio::buffer_fields(formatted.string_literal(0), 6u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by { close(); }
    have stdio::buffer_fields(formatted.string_literal(0), 5u64, 1, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Byte(116u8), List<PrintField>::Nil) by { close(); }
    have stdio::buffer_fields(formatted.string_literal(0), 4u64, 2, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Byte(97u8), List<PrintField>::Cons(PrintField::Byte(116u8), List<PrintField>::Nil)) by { close(); }
    have stdio::buffer_fields(formatted.string_literal(0), 3u64, 3, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Byte(109u8), List<PrintField>::Cons(PrintField::Byte(97u8), List<PrintField>::Cons(PrintField::Byte(116u8), List<PrintField>::Nil))) by { close(); }
    have stdio::buffer_fields(formatted.string_literal(0), 2u64, 4, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Byte(114u8), List<PrintField>::Cons(PrintField::Byte(109u8), List<PrintField>::Cons(PrintField::Byte(97u8), List<PrintField>::Cons(PrintField::Byte(116u8), List<PrintField>::Nil)))) by { close(); }
    have stdio::buffer_fields(formatted.string_literal(0), 1u64, 5, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Byte(111u8), List<PrintField>::Cons(PrintField::Byte(114u8), List<PrintField>::Cons(PrintField::Byte(109u8), List<PrintField>::Cons(PrintField::Byte(97u8), List<PrintField>::Cons(PrintField::Byte(116u8), List<PrintField>::Nil))))) by { close(); }
    have stdio::buffer_fields(formatted.string_literal(0), 0u64, 6, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Byte(102u8), List<PrintField>::Cons(PrintField::Byte(111u8), List<PrintField>::Cons(PrintField::Byte(114u8), List<PrintField>::Cons(PrintField::Byte(109u8), List<PrintField>::Cons(PrintField::Byte(97u8), List<PrintField>::Cons(PrintField::Byte(116u8), List<PrintField>::Nil)))))) by { close(); }
    have stdio::output_size(List<PrintField>::Nil) == 0u64 by { close(); }
    have stdio::output_size(List<PrintField>::Cons(PrintField::Byte(116u8), List<PrintField>::Nil)) == 1u64 by { close(); }
    have stdio::output_size(List<PrintField>::Cons(PrintField::Byte(97u8), List<PrintField>::Cons(PrintField::Byte(116u8), List<PrintField>::Nil))) == 2u64 by { close(); }
    have stdio::output_size(List<PrintField>::Cons(PrintField::Byte(109u8), List<PrintField>::Cons(PrintField::Byte(97u8), List<PrintField>::Cons(PrintField::Byte(116u8), List<PrintField>::Nil)))) == 3u64 by { close(); }
    have stdio::output_size(List<PrintField>::Cons(PrintField::Byte(114u8), List<PrintField>::Cons(PrintField::Byte(109u8), List<PrintField>::Cons(PrintField::Byte(97u8), List<PrintField>::Cons(PrintField::Byte(116u8), List<PrintField>::Nil))))) == 4u64 by { close(); }
    have stdio::output_size(List<PrintField>::Cons(PrintField::Byte(111u8), List<PrintField>::Cons(PrintField::Byte(114u8), List<PrintField>::Cons(PrintField::Byte(109u8), List<PrintField>::Cons(PrintField::Byte(97u8), List<PrintField>::Cons(PrintField::Byte(116u8), List<PrintField>::Nil)))))) == 5u64 by { close(); }
    have stdio::output_size(List<PrintField>::Cons(PrintField::Byte(102u8), List<PrintField>::Cons(PrintField::Byte(111u8), List<PrintField>::Cons(PrintField::Byte(114u8), List<PrintField>::Cons(PrintField::Byte(109u8), List<PrintField>::Cons(PrintField::Byte(97u8), List<PrintField>::Cons(PrintField::Byte(116u8), List<PrintField>::Nil))))))) == 6u64 by { close(); }
    step(snprintf, { n: 6u64, count: 0, lengths: List<uint64>::Nil, fields: List<PrintField>::Cons(PrintField::Byte(102u8), List<PrintField>::Cons(PrintField::Byte(111u8), List<PrintField>::Cons(PrintField::Byte(114u8), List<PrintField>::Cons(PrintField::Byte(109u8), List<PrintField>::Cons(PrintField::Byte(97u8), List<PrintField>::Cons(PrintField::Byte(116u8), List<PrintField>::Nil)))))) });
}
```

```expect
pass
```

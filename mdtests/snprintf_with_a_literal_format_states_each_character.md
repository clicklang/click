# A literal format states each byte and the terminator

The field plan records the literal byte; the contract supplies its value and the terminator.

```c filename=out.c
int snprintf(char *buffer, unsigned long size, const char *format, ...);
int run(char *buf) { return snprintf(buf, 3, "A"); }
```
```click
import click::c::stdio;
import click::c::string;
verifying "out.c";

int run(char buf[]) {
    owns buf[0..3];
    ensures result == 1;
    ensures buf[0] == 65;
    ensures buf[1] == 0;
} by {
    have run.string_literal(0)[0] == 65 by { close(); }
    have stdio::buffer_fields(run.string_literal(0), 1u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by { close(); }
    have stdio::buffer_fields(run.string_literal(0), 0u64, 1, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Byte(65u8), List<PrintField>::Nil) by { close(); }
    have stdio::output_size(List<PrintField>::Cons(PrintField::Byte(65u8), List<PrintField>::Nil)) == 1u64 by { close(); }
    have stdio::output_byte(List<PrintField>::Cons(PrintField::Byte(65u8), List<PrintField>::Nil), 0u64) == PrintByte::Rendered(65u8) by { close(); }
    step(snprintf, { n: 1u64, count: 0, lengths: List<uint64>::Nil, fields: List<PrintField>::Cons(PrintField::Byte(65u8), List<PrintField>::Nil) });
    have buf[0] == 65 by {
        instantiate(forall (k: uint64) { k < stdio::output_size(List<PrintField>::Cons(PrintField::Byte(65u8), List<PrintField>::Nil)) and to_integer(k) + 1 < 3 implies ((buf + k) as (uint8*))[0u64] == match stdio::output_byte(List<PrintField>::Cons(PrintField::Byte(65u8), List<PrintField>::Nil), k) { PrintByte::Rendered(b) => b, PrintByte::Copy(p, j) => p[j] } }, 0u64);
        have 0u64 < stdio::output_size(List<PrintField>::Cons(PrintField::Byte(65u8), List<PrintField>::Nil)) and to_integer(0u64) + 1 < 3 by { close(); }
        have match stdio::output_byte(List<PrintField>::Cons(PrintField::Byte(65u8), List<PrintField>::Nil), 0u64) { PrintByte::Rendered(b) => b, PrintByte::Copy(p, j) => p[j] } == 65u8 by { close(); }
        have (buf as (uint8*))[0u64] == 65u8 by { close(); }
        close();
    }
    step();
    have result == 1 by { close(); }
    have result as uint64 < 3u64 by { close(); }
    have buf[1] == 0 by { close(); }
}
```

```expect
pass
```

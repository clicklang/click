# A promoted character and a literal percent each contribute one byte

The `%c` conversion takes the low byte of 321. The `%%` directive writes
one percent sign without consuming another argument. A named field plan
lets both byte proofs instantiate the same postcondition.

```c filename=out.c
int snprintf(char *buffer, unsigned long size, const char *format, ...);
int run(char *buf) { return snprintf(buf, 3, "%c%%", 321); }
```
```click
import click::c::stdio;
import click::c::string;
verifying "out.c";

function plan() -> List<PrintField> {
    List<PrintField>::Cons(PrintField::Byte(65u8),
        List<PrintField>::Cons(PrintField::Byte(37u8), List<PrintField>::Nil))
}

int run(char buf[]) {
    owns buf[0..3];
    ensures result == 2;
    ensures buf[0] == 65;
    ensures buf[1] == 37;
    ensures buf[2] == 0;
} by {
    have plan() == List<PrintField>::Cons(PrintField::Byte(65u8),
        List<PrintField>::Cons(PrintField::Byte(37u8), List<PrintField>::Nil)) by {
        reveal(plan());
        close();
    }
    have stdio::output_size(plan()) == 2u64 by close();
    have stdio::output_byte(plan(), 0u64) == PrintByte::Rendered(65u8) by close();
    have stdio::print_length(PrintField::Byte(65u8)) == 1u64 by close();
    have stdio::output_byte(List<PrintField>::Cons(PrintField::Byte(37u8), List<PrintField>::Nil), 0u64)
        == PrintByte::Rendered(37u8) by close();
    have stdio::output_byte(plan(), 1u64) == PrintByte::Rendered(37u8) by close();
    step(snprintf, { count: 0, lengths: List<uint64>::Nil, fields: plan() });
    have buf[0] == 65 by {
        instantiate(forall (k: uint64) {
            k < stdio::output_size(plan()) and to_integer(k) + 1 < 3 implies
                ((buf + k) as (uint8*))[0u64] == match stdio::output_byte(plan(), k) {
                    PrintByte::Rendered(b) => b, PrintByte::Copy(p, j) => p[j]
                }
        }, 0u64);
        have 0u64 < stdio::output_size(plan()) and to_integer(0u64) + 1 < 3 by close();
        have match stdio::output_byte(plan(), 0u64) {
            PrintByte::Rendered(b) => b, PrintByte::Copy(p, j) => p[j]
        } == 65u8 by close();
        have (buf as (uint8*))[0u64] == 65u8 by close();
        close();
    }
    have buf[1] == 37 by {
        instantiate(forall (k: uint64) {
            k < stdio::output_size(plan()) and to_integer(k) + 1 < 3 implies
                ((buf + k) as (uint8*))[0u64] == match stdio::output_byte(plan(), k) {
                    PrintByte::Rendered(b) => b, PrintByte::Copy(p, j) => p[j]
                }
        }, 1u64);
        have 1u64 < stdio::output_size(plan()) and to_integer(1u64) + 1 < 3 by close();
        have match stdio::output_byte(plan(), 1u64) {
            PrintByte::Rendered(b) => b, PrintByte::Copy(p, j) => p[j]
        } == 37u8 by close();
        have ((buf + 1u64) as (uint8*))[0u64] == 37u8 by close();
        close();
    }
    step();
    have result == 2 by close();
    have result as uint64 < 3u64 by close();
    have buf[2] == 0 by close();
}
```

```expect
pass
```

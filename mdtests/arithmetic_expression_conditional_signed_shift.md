# A signed left shift retains the guard on an inline expression

Each shift's overflow check compares `n` with the unsigned shift of the
maximum by the masked count, while the guard compares `n` with the signed
shift of the maximum by `d`. Under the guard's count bound, each step links
the two explicitly: the masked count is `d`, and the two shifts of the
maximum have the same value.

```c filename=arithmetic.c
int32 shift32(int32 n, uint32 d) {
    return (d < 31u && n >= 0 && n <= (2147483647 >> d)) ? n << d : 0;
}

int64 shift64(int64 n, uint64 d) {
    return d < 63uLL && n >= 0 && n <= (9223372036854775807LL >> d) && (n << d) != 0;
}
```

```click
verifying "arithmetic.c";

int32 shift32(int32 n, uint32 d) {
    ensures true;
} by {
    if d < 31u32 {
        if n >= 0 {
            if to_integer(n as int32) <= to_integer((2147483647 >> d) as int32) {
                step() {
                    requires (d < 31u32 and n >= 0) implies not d >= 32u32 by close();
                    requires ((d < 31u32 and n >= 0) and to_integer(n as int32) <= to_integer((2147483647 >> d) as int32)) implies (not d >= 32u32 and not n < 0 and to_integer(n as int32) <= to_integer(2147483647u32 >> (d & 31u32))) by {
                        have (d & 31u32) == d by close();
                        have to_integer(2147483647u32 >> (d & 31u32)) == to_integer(2147483647 >> d) by close();
                        close();
                    }
                }
            } else {
                step();
            }
        } else {
            step();
        }
    } else {
        step();
    }
}
int64 shift64(int64 n, uint64 d) {
    ensures true;
} by {
    step() {
        requires (d < 63u64 and n >= 0i64) implies not d >= 64u64 by close();
        requires ((d < 63u64 and n >= 0i64) and n <= 9223372036854775807i64 >> d) implies (not d >= 64u64 and not n < 0i64 and to_integer(n) <= to_integer(9223372036854775807u64 >> (d & 63u64))) by {
            intro() {
                have (d & 63u64) == d by close();
                have to_integer(9223372036854775807u64 >> (d & 63u64)) == to_integer(9223372036854775807i64 >> d) by close();
                close();
            }
        }
    }
}
```

```expect
pass
```

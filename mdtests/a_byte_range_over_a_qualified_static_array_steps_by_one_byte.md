# A byte range over a qualified static array steps by one byte

`owns data::bytes[0..3]` for a file-scope `unsigned char bytes[3]` in the
source aliased `data` owns three `uint8` cells. A range over a qualified
object keeps the object its name resolves to, so it elaborates from that
object's declared type. Were it `int32` cells, the store to `bytes[1]` would
rewrite the cell holding `bytes[2]` too.

```c filename=a_byte_range_over_a_qualified_static_array_steps_by_one_byte.c
static unsigned char bytes[3] = {1, 2, 3};
void clear_middle(void) { bytes[1] = 0; }
```

```click
verifying "a_byte_range_over_a_qualified_static_array_steps_by_one_byte.c" as data;

void clear_middle() {
    owns data::bytes[0..3];
    ensures data::bytes[1] == 0;
    ensures data::bytes[2] == old(data::bytes[2]);
}
```

```expect
pass
```

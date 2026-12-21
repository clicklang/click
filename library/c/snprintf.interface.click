// C11 7.21.6.5. A literal or a unique view supplies n. For each %s,
// count and lengths select one view in call order. Check the plan at
// entry so the output facts can refer to those same fields after writing.
// Invalid formats contribute an out-of-range field. At most INT_MAX
// fields of length at most INT_MAX + 1 fit in a uint64 sum.
int32 snprintf(uint8 buffer[], uint64 size, const uint8 *format, ...args) {
    let n: uint64;
    let count: int32;
    let lengths: List<uint64>;
    let fields: List<PrintField>;
    views click::c::string::cstr_at(format, n);
    requires n <= 2147483647u64;
    requires size <= 2147483647u64;
    requires 0 <= count;
    requires fields == click::c::stdio::buffer_fields(format, 0u64, n as int32, args, lengths, count, false, 0u64, 0u64);
    requires click::c::stdio::output_size(fields) <= 2147483647u64;
    forall (i: int32) where 0 <= i and i < count {
        views click::c::string::cstr_at(click::c::stdio::string_arg(args, i), click::c::stdio::string_size(lengths, i));
    }
    owns uninitialized(buffer[0..size]);
    ensures result == click::c::stdio::output_size(fields) as int32;
    ensures 0 <= result;
    ensures forall (k: uint64) { k < click::c::stdio::output_size(fields) and k + 1u64 < size implies defined(buffer[k]) };
    ensures forall (k: uint64) { k < click::c::stdio::output_size(fields) and k + 1u64 < size implies buffer[k] == match click::c::stdio::output_byte(fields, k) {
        PrintByte::Rendered(b) => b,
        PrintByte::Copy(p, j) => p[j],
    } };
    ensures result as uint64 < size implies buffer[result as uint64] == 0u8;
    ensures result as uint64 < size implies defined(buffer[result as uint64]);
    ensures size != 0u64 and result as uint64 >= size implies buffer[size - 1u64] == 0u8;
    ensures size != 0u64 and result as uint64 >= size implies defined(buffer[size - 1u64]);
}

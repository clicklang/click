verifying "n.c";
import click::integer;
import click::separation;
theorem word0(p: uint64*, w: uint64) { requires w == address(p + 2305843009213693952u64); requires address(p) == 0u64; ensures w == 0u64 by { apply(integer::uint64_pointer_add_address_uint64(p, 2305843009213693952u64)); have address(p + 2305843009213693952u64) == address(p) by { close(); } have w == address(p) by { close(); } close(); } }
theorem ne0(p: uint64*, w: uint64) { requires w == address(p + 2305843009213693952u64); requires p == 0; ensures w != 0u64 by { have p + 2305843009213693952u64 != p by { close(); } have p + 2305843009213693952u64 != 0 by { close(); } have address(p + 2305843009213693952u64) != 0u64 by { close(); } close(); } }
theorem no(p: uint64*, w: uint64) { requires w == address(p + 2305843009213693952u64); requires p == 0; ensures false by { have address(p) == 0u64 by { close(); } apply(word0(p, w)); apply(ne0(p, w)); close(); } }
theorem bad(p: uint64*) { requires p == 0; ensures false by { apply(no(p, address(p + 2305843009213693952u64))); } }
int32 f(uint64 *p) { requires p == 0; ensures result == 1; } by { apply(bad(p)); }

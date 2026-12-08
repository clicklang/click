import "short-prefix.click";
import "byte.click";
import click::integer;

// One mathematical scalar recurrence, reused for each unchanged DO16 lane.
theorem zlib_component_step(bytes: uint8[], n: int32) {
 requires 0 <= n;
 requires n < 2147483647;
 ensures adler_byte_sum(bytes, n + 1) == adler_byte_sum(bytes, n) + zlib_byte_integer(bytes[n]) by {
  have 0 < to_integer(n + 1) by deduce(0 <= n, n < 2147483647);
  apply(adler_sum_append(bytes, n + 1));
  have to_integer(n + 1 - 1) == to_integer(n) by deduce(0 <= n, n < 2147483647);
  reveal(zlib_byte_integer(bytes[n]));
  rewrite(zlib_byte_integer(bytes[n]), (to_integer(((bytes[n] as uint8) as int32)) : Integer));
  rewrite(to_integer(n), to_integer(((n + 1) - 1)));
  close();
 }
 ensures adler_weighted_sum(bytes, n + 1, n + 1) == adler_weighted_sum(bytes, n, n) + adler_byte_sum(bytes, n + 1) by {
  have 0 < to_integer(n + 1) by deduce(0 <= n, n < 2147483647);
  apply(adler_weighted_prefix_step(bytes, n + 1));
  have to_integer(n + 1 - 1) == to_integer(n) by deduce(0 <= n, n < 2147483647);
  close();
 }
}

theorem zlib_reduced_result(bytes: uint8[], length: int32, a: uint64, b: uint64) {
 requires to_integer(a) == 1 + adler_byte_sum(bytes, length);
 requires to_integer(b) == to_integer(length) + adler_weighted_sum(bytes, length, length);
 ensures to_integer((a % 65521u64) | ((b % 65521u64) << 16)) == adler_spec_checksum(bytes, length, 1, 0) by {
  apply(integer::uint64_remainder_to_integer(a, 65521u64));
  apply(integer::uint64_remainder_to_integer(b, 65521u64));
  apply(integer::positive_divisor_remainder_upper(to_integer(a), 65521));
  apply(integer::positive_divisor_remainder_upper(to_integer(b), 65521));
  have to_integer(a % 65521u64) <= 65535 by deduce(
   to_integer(a % 65521u64) == truncating_remainder(to_integer(a), 65521),
   truncating_remainder(to_integer(a), 65521) <= (65521 - 1)
  );
  have to_integer(b % 65521u64) <= 65535 by deduce(
   to_integer(b % 65521u64) == truncating_remainder(to_integer(b), 65521),
   truncating_remainder(to_integer(b), 65521) <= (65521 - 1)
  );
  apply(integer::uint64_pack_uint16_to_integer(a % 65521u64, b % 65521u64));
  have adler_spec_a(bytes, length, 1) == to_integer(a % 65521u64) by {
   reveal(adler_spec_a(bytes, length, 1));
   rewrite(adler_spec_a(bytes, length, 1), (truncating_remainder((to_integer(1) + adler_byte_sum(bytes, length)), 65521) : Integer));
   rewrite(1 + adler_byte_sum(bytes, length), to_integer(a));
   deduce(to_integer(a % 65521u64) == truncating_remainder(to_integer(a), 65521));
  }
  have adler_spec_b(bytes, length, 1, 0) == to_integer(b % 65521u64) by {
   reveal(adler_spec_b(bytes, length, 1, 0));
   rewrite(adler_spec_b(bytes, length, 1, 0), (truncating_remainder((to_integer(0) + (to_integer(length) * to_integer(1)) + adler_weighted_sum(bytes, length, length)), 65521) : Integer));
   have 0 + to_integer(length) * 1 + adler_weighted_sum(bytes, length, length) == to_integer(b) by deduce(
    to_integer(b) == to_integer(length) + adler_weighted_sum(bytes, length, length)
   );
   rewrite(0 + to_integer(length) * 1 + adler_weighted_sum(bytes, length, length), to_integer(b));
   deduce(to_integer(b % 65521u64) == truncating_remainder(to_integer(b), 65521));
  }
  reveal(adler_spec_checksum(bytes, length, 1, 0));
  rewrite(adler_spec_checksum(bytes, length, 1, 0), (((65536 * adler_spec_b(bytes, length, 1, 0)) + adler_spec_a(bytes, length, 1)) : Integer));
  deduce(
   to_integer((a % 65521u64) | ((b % 65521u64) << 16)) == to_integer(a % 65521u64) + 65536 * to_integer(b % 65521u64),
   adler_spec_a(bytes, length, 1) == to_integer(a % 65521u64),
   adler_spec_b(bytes, length, 1, 0) == to_integer(b % 65521u64)
  );
 }
}

// A checked native recurrence for one original C addition pair within a batch.
// The byte equality is over C's promoted value; neither memory nor a callee
// checksum summary is assumed by this lemma.
theorem zlib_native_component_step(bytes: uint8[], n: int32, a: uint64, b: uint64, value: uint8) {
 requires 0 <= n;
 requires n < 5552;
 requires value as int32 == bytes[n] as int32;
 requires to_integer(a) == 1 + adler_byte_sum(bytes, n);
 requires to_integer(b) == to_integer(n) + adler_weighted_sum(bytes, n, n);
 requires to_integer(a) <= 1 + 255 * to_integer(n);
 requires to_integer(b) <= 1415761 * to_integer(n);
 ensures to_integer(a + value as uint32 as uint64) == 1 + adler_byte_sum(bytes, n + 1)
     and to_integer(b + (a + value as uint32 as uint64)) == to_integer(n + 1) + adler_weighted_sum(bytes, n + 1, n + 1)
     and to_integer(a + value as uint32 as uint64) <= 1 + 255 * to_integer(n + 1)
     and to_integer(b + (a + value as uint32 as uint64)) <= 1415761 * to_integer(n + 1)
     and to_integer(a + value as uint32 as uint64) == to_integer(a) + to_integer(value as uint32 as uint64)
     and to_integer(b + (a + value as uint32 as uint64)) == to_integer(b) + to_integer(a + value as uint32 as uint64) by {
  have n <= 5551 by deduce(n < 5552);
  have n < 2147483647 by deduce(n < 5552);
  have defined(n + 1) by close();
  have to_integer(n + 1) == to_integer(n) + to_integer(1);
  apply(zlib_byte_u64(value));
  apply(zlib_byte_integer_identity(value));
  apply(zlib_equal_byte_integers(value, bytes[n]));
  apply(zlib_component_step(bytes, n));
  have to_integer(a) + to_integer(value as uint32 as uint64) <= 1415761 by deduce(
   to_integer(a) <= 1 + 255 * to_integer(n),
   to_integer(n) <= 5551,
   to_integer(value as uint32 as uint64) == to_integer(value as int32),
   to_integer(value as int32) <= 255
  );
  have to_integer(a) + to_integer(value as uint32 as uint64) <= 18446744073709551615 by deduce(to_integer(a) + to_integer(value as uint32 as uint64) <= 1415761);
  apply(integer::uint64_add_to_integer(a, value as uint32 as uint64));
  have to_integer(a + value as uint32 as uint64) <= 1415761 by deduce(
   to_integer(a + value as uint32 as uint64) == to_integer(a) + to_integer(value as uint32 as uint64),
   to_integer(a) + to_integer(value as uint32 as uint64) <= 1415761
  );
  have to_integer(b) + to_integer(a + value as uint32 as uint64) <= 18446744073709551615 by deduce(
   to_integer(b) <= 1415761 * to_integer(n),
   to_integer(n) <= 5551,
   to_integer(a + value as uint32 as uint64) <= 1415761
  );
  apply(integer::uint64_add_to_integer(b, a + value as uint32 as uint64));
  have to_integer(a + value as uint32 as uint64) == 1 + adler_byte_sum(bytes, n + 1) by deduce(
   to_integer(a + value as uint32 as uint64) == to_integer(a) + to_integer(value as uint32 as uint64),
   to_integer(a) == 1 + adler_byte_sum(bytes, n),
   to_integer(value as uint32 as uint64) == to_integer(value as int32),
   zlib_byte_integer(value) == to_integer(value as int32),
   zlib_byte_integer(value) == zlib_byte_integer(bytes[n]),
   adler_byte_sum(bytes, n + 1) == adler_byte_sum(bytes, n) + zlib_byte_integer(bytes[n])
  );
  have to_integer(b + (a + value as uint32 as uint64)) == to_integer(n + 1) + adler_weighted_sum(bytes, n + 1, n + 1) by deduce(
   to_integer(b + (a + value as uint32 as uint64)) == to_integer(b) + to_integer(a + value as uint32 as uint64),
   to_integer(b) == to_integer(n) + adler_weighted_sum(bytes, n, n),
   to_integer(a + value as uint32 as uint64) == 1 + adler_byte_sum(bytes, n + 1),
   adler_weighted_sum(bytes, n + 1, n + 1) == adler_weighted_sum(bytes, n, n) + adler_byte_sum(bytes, n + 1),
   to_integer(n + 1) == to_integer(n) + to_integer(1)
  );
  have to_integer(a + value as uint32 as uint64) <= 1 + 255 * to_integer(n + 1) by deduce(
   to_integer(a + value as uint32 as uint64) == to_integer(a) + to_integer(value as uint32 as uint64),
   to_integer(a) <= 1 + 255 * to_integer(n),
   to_integer(value as uint32 as uint64) == to_integer(value as int32),
   to_integer(value as int32) <= 255,
   to_integer(n + 1) == to_integer(n) + to_integer(1)
  );
  have to_integer(b + (a + value as uint32 as uint64)) <= 1415761 * to_integer(n + 1) by deduce(
   to_integer(b + (a + value as uint32 as uint64)) == to_integer(b) + to_integer(a + value as uint32 as uint64),
   to_integer(b) <= 1415761 * to_integer(n),
   to_integer(a + value as uint32 as uint64) <= 1415761,
   to_integer(n + 1) == to_integer(n) + to_integer(1)
  );
  close();
 }
}

import click::integer;
import "full-stream-helpers.click";

function zlib_seed_a(word: uint64) -> uint64 { word & 65535u64 }
function zlib_seed_b(word: uint64) -> uint64 { (word >> 16) & 65535u64 }

theorem zlib_general_raw_seeded_batch_concat(bytes: uint8[], prefix: int32, length: int32, a: uint64, b: uint64, a0: uint64, b0: uint64, initial_a: Integer, initial_b: Integer) {
 requires 0 <= initial_a;
 requires initial_a <= 65520;
 requires 0 <= initial_b;
 requires 0 <= prefix;
 requires 0 <= length;
 requires to_integer(prefix) <= to_integer(2147483647 - length);
 requires defined(prefix + length);
 requires a0 <= 1500000u64;
 requires to_integer(a0 % 65521u64) == adler_spec_a(bytes, prefix, initial_a);
 requires to_integer(b0 % 65521u64) == adler_spec_b(bytes, prefix, initial_a, initial_b);
 requires to_integer(a) == to_integer(a0) + adler_byte_sum(bytes + prefix, length);
 requires to_integer(b) == to_integer(b0) + to_integer(length) * to_integer(a0) + adler_weighted_sum(bytes + prefix, length, length);
 ensures to_integer(a % 65521u64) == adler_spec_a(bytes, prefix + length, initial_a) by {
  apply(zlib_seeded_reduced_components(bytes + prefix, length, a, b, a0, b0));
  apply(integer::uint64_remainder_to_integer(a0, 65521u64));
  apply(adler_sum_nonnegative(bytes + prefix, length));
  apply(adler_residue_add_left(to_integer(a0), adler_byte_sum(bytes + prefix, length)));
  have adler_spec_a(bytes + prefix, length, to_integer(a0)) == adler_spec_a(bytes + prefix, length, to_integer(a0 % 65521u64)) by {
   reveal(adler_spec_a(bytes + prefix, length, to_integer(a0)));
   rewrite(adler_spec_a(bytes + prefix, length, to_integer(a0)), (truncating_remainder((to_integer(to_integer(a0)) + adler_byte_sum((bytes + prefix), length)), 65521) : Integer));
   reveal(adler_spec_a(bytes + prefix, length, to_integer(a0 % 65521u64)));
   rewrite(adler_spec_a(bytes + prefix, length, to_integer(a0 % 65521u64)), (truncating_remainder((to_integer(to_integer((a0 % 65521u64))) + adler_byte_sum((bytes + prefix), length)), 65521) : Integer));
   rewrite(to_integer(a0 % 65521u64), truncating_remainder(to_integer(a0), 65521)); close();
  }
  have to_integer(a % 65521u64) == adler_spec_a(bytes + prefix, length, adler_spec_a(bytes, prefix, initial_a)) by {
   rewrite(adler_spec_a(bytes, prefix, initial_a), to_integer(a0 % 65521u64));
   deduce(
    to_integer(a % 65521u64) == adler_spec_a(bytes + prefix, length, to_integer(a0)),
    adler_spec_a(bytes + prefix, length, to_integer(a0)) == adler_spec_a(bytes + prefix, length, to_integer(a0 % 65521u64))
   );
  }
  apply(adler_spec_a_concat(bytes, prefix, length, initial_a));
  deduce(to_integer(a % 65521u64) == adler_spec_a(bytes + prefix, length, adler_spec_a(bytes, prefix, initial_a)), adler_spec_a(bytes, prefix + length, initial_a) == adler_spec_a(bytes + prefix, length, adler_spec_a(bytes, prefix, initial_a)));
 }
 ensures to_integer(b % 65521u64) == adler_spec_b(bytes, prefix + length, initial_a, initial_b) by {
  apply(zlib_seeded_reduced_components(bytes + prefix, length, a, b, a0, b0));
  apply(integer::uint64_remainder_to_integer(a0, 65521u64)); apply(integer::uint64_remainder_to_integer(b0, 65521u64));
  apply(adler_weighted_nonnegative(bytes + prefix, length));
  have length <= 2147483647 by close();
  have to_integer(a0) <= 549755879424 by deduce(to_integer(a0) <= 1500000);
  have 0 <= to_integer(length) by deduce(to_integer(0) <= to_integer(length));
  have to_integer(length) <= 2147483647 by deduce(to_integer(length) <= to_integer(2147483647));
  apply(adler_residue_seed_update(to_integer(a0), to_integer(b0), to_integer(length), adler_weighted_sum(bytes + prefix, length, length)));
  have adler_spec_b(bytes + prefix, length, to_integer(a0), to_integer(b0)) == adler_spec_b(bytes + prefix, length, to_integer(a0 % 65521u64), to_integer(b0 % 65521u64)) by {
   reveal(adler_spec_b(bytes + prefix, length, to_integer(a0), to_integer(b0)));
   rewrite(adler_spec_b(bytes + prefix, length, to_integer(a0), to_integer(b0)), (truncating_remainder((to_integer(to_integer(b0)) + (to_integer(length) * to_integer(to_integer(a0))) + adler_weighted_sum((bytes + prefix), length, length)), 65521) : Integer));
   reveal(adler_spec_b(bytes + prefix, length, to_integer(a0 % 65521u64), to_integer(b0 % 65521u64)));
   rewrite(adler_spec_b(bytes + prefix, length, to_integer(a0 % 65521u64), to_integer(b0 % 65521u64)), (truncating_remainder((to_integer(to_integer((b0 % 65521u64))) + (to_integer(length) * to_integer(to_integer((a0 % 65521u64)))) + adler_weighted_sum((bytes + prefix), length, length)), 65521) : Integer));
   rewrite(to_integer(a0 % 65521u64), truncating_remainder(to_integer(a0), 65521));
   rewrite(to_integer(b0 % 65521u64), truncating_remainder(to_integer(b0), 65521)); close();
  }
  have to_integer(b % 65521u64) == adler_spec_b(bytes + prefix, length, adler_spec_a(bytes, prefix, initial_a), adler_spec_b(bytes, prefix, initial_a, initial_b)) by {
   rewrite(adler_spec_a(bytes, prefix, initial_a), to_integer(a0 % 65521u64));
   rewrite(adler_spec_b(bytes, prefix, initial_a, initial_b), to_integer(b0 % 65521u64));
   deduce(
    to_integer(b % 65521u64) == adler_spec_b(bytes + prefix, length, to_integer(a0), to_integer(b0)),
    adler_spec_b(bytes + prefix, length, to_integer(a0), to_integer(b0)) == adler_spec_b(bytes + prefix, length, to_integer(a0 % 65521u64), to_integer(b0 % 65521u64))
   );
  }
  apply(adler_spec_b_concat(bytes, prefix, length, initial_a, initial_b));
  deduce(to_integer(b % 65521u64) == adler_spec_b(bytes + prefix, length, adler_spec_a(bytes, prefix, initial_a), adler_spec_b(bytes, prefix, initial_a, initial_b)), adler_spec_b(bytes, prefix + length, initial_a, initial_b) == adler_spec_b(bytes + prefix, length, adler_spec_a(bytes, prefix, initial_a), adler_spec_b(bytes, prefix, initial_a, initial_b)));
 }
}

theorem zlib_general_components_pack(bytes: uint8[], length: int32, a: uint64, b: uint64, initial_a: Integer, initial_b: Integer) {
 requires to_integer(a % 65521u64) == adler_spec_a(bytes, length, initial_a);
 requires to_integer(b % 65521u64) == adler_spec_b(bytes, length, initial_a, initial_b);
 ensures to_integer((a % 65521u64) | ((b % 65521u64) << 16)) == adler_spec_checksum(bytes, length, initial_a, initial_b) by {
  apply(zlib_reduced_component_bound(a));
  apply(zlib_reduced_component_bound(b));
  have to_integer(a % 65521u64) <= 65535 by deduce(to_integer(a % 65521u64) <= 65520);
  have to_integer(b % 65521u64) <= 65535 by deduce(to_integer(b % 65521u64) <= 65520);
  apply(integer::uint64_pack_uint16_to_integer(a % 65521u64, b % 65521u64));
  reveal(adler_spec_checksum(bytes, length, initial_a, initial_b));
  rewrite(adler_spec_checksum(bytes, length, initial_a, initial_b), (((65536 * adler_spec_b(bytes, length, initial_a, initial_b)) + adler_spec_a(bytes, length, initial_a)) : Integer));
  deduce(
   to_integer((a % 65521u64) | ((b % 65521u64) << 16)) == to_integer(a % 65521u64) + 65536 * to_integer(b % 65521u64),
   to_integer(a % 65521u64) == adler_spec_a(bytes, length, initial_a),
   to_integer(b % 65521u64) == adler_spec_b(bytes, length, initial_a, initial_b)
  );
 }
}

// Seeded uint64 joins: an int32-counted batch or tail follows a uint64 prefix.
theorem zlib_general_seeded_batch_concat_u64(bytes: uint8[], prefix: uint64, length: int32, count: uint64, a: uint64, b: uint64, a0: uint64, b0: uint64, initial_a: Integer, initial_b: Integer) {
 requires 0 <= initial_a;
 requires initial_a <= 65520;
 requires 0 <= initial_b;
 requires to_integer(length) == to_integer(count);
 requires to_integer(prefix) + to_integer(count) <= 18446744073709551615;
 requires to_integer(a0) == adler_spec_a_u64(bytes, prefix, initial_a);
 requires to_integer(b0) == adler_spec_b_u64(bytes, prefix, initial_a, initial_b);
 requires to_integer(a) == to_integer(a0) + adler_byte_sum(bytes + prefix, length);
 requires to_integer(b) == to_integer(b0) + to_integer(length) * to_integer(a0) + adler_weighted_sum(bytes + prefix, length, length);
 ensures to_integer(a % 65521u64) == adler_spec_a_u64(bytes, prefix + count, initial_a) by {
  apply(zlib_seeded_reduced_components(bytes + prefix, length, a, b, a0, b0));
  apply(adler_spec_a_bridge(bytes + prefix, length, count, to_integer(a0)));
  apply(adler_spec_a_concat_u64(bytes, prefix, count, initial_a));
  have to_integer(a % 65521u64) == adler_spec_a_u64(bytes + prefix, count, adler_spec_a_u64(bytes, prefix, initial_a)) by {
   rewrite(adler_spec_a_u64(bytes, prefix, initial_a), to_integer(a0));
   deduce(
    to_integer(a % 65521u64) == adler_spec_a(bytes + prefix, length, to_integer(a0)),
    adler_spec_a(bytes + prefix, length, to_integer(a0)) == adler_spec_a_u64(bytes + prefix, count, to_integer(a0))
   );
  }
  deduce(
   to_integer(a % 65521u64) == adler_spec_a_u64(bytes + prefix, count, adler_spec_a_u64(bytes, prefix, initial_a)),
   adler_spec_a_u64(bytes, prefix + count, initial_a) == adler_spec_a_u64(bytes + prefix, count, adler_spec_a_u64(bytes, prefix, initial_a))
  );
 }
 ensures to_integer(b % 65521u64) == adler_spec_b_u64(bytes, prefix + count, initial_a, initial_b) by {
  apply(zlib_seeded_reduced_components(bytes + prefix, length, a, b, a0, b0));
  apply(adler_spec_b_bridge(bytes + prefix, length, count, to_integer(a0), to_integer(b0)));
  apply(adler_spec_b_concat_u64(bytes, prefix, count, initial_a, initial_b));
  have to_integer(b % 65521u64) == adler_spec_b_u64(bytes + prefix, count, adler_spec_a_u64(bytes, prefix, initial_a), adler_spec_b_u64(bytes, prefix, initial_a, initial_b)) by {
   rewrite(adler_spec_a_u64(bytes, prefix, initial_a), to_integer(a0));
   rewrite(adler_spec_b_u64(bytes, prefix, initial_a, initial_b), to_integer(b0));
   deduce(
    to_integer(b % 65521u64) == adler_spec_b(bytes + prefix, length, to_integer(a0), to_integer(b0)),
    adler_spec_b(bytes + prefix, length, to_integer(a0), to_integer(b0)) == adler_spec_b_u64(bytes + prefix, count, to_integer(a0), to_integer(b0))
   );
  }
  deduce(
   to_integer(b % 65521u64) == adler_spec_b_u64(bytes + prefix, count, adler_spec_a_u64(bytes, prefix, initial_a), adler_spec_b_u64(bytes, prefix, initial_a, initial_b)),
   adler_spec_b_u64(bytes, prefix + count, initial_a, initial_b) == adler_spec_b_u64(bytes + prefix, count, adler_spec_a_u64(bytes, prefix, initial_a), adler_spec_b_u64(bytes, prefix, initial_a, initial_b))
  );
 }
}

theorem zlib_general_raw_seeded_batch_concat_u64(bytes: uint8[], prefix: uint64, length: int32, count: uint64, a: uint64, b: uint64, a0: uint64, b0: uint64, initial_a: Integer, initial_b: Integer) {
 requires 0 <= initial_a;
 requires initial_a <= 65520;
 requires 0 <= initial_b;
 requires 0 <= length;
 requires to_integer(length) == to_integer(count);
 requires to_integer(prefix) + to_integer(count) <= 18446744073709551615;
 requires a0 <= 1500000u64;
 requires to_integer(a0 % 65521u64) == adler_spec_a_u64(bytes, prefix, initial_a);
 requires to_integer(b0 % 65521u64) == adler_spec_b_u64(bytes, prefix, initial_a, initial_b);
 requires to_integer(a) == to_integer(a0) + adler_byte_sum(bytes + prefix, length);
 requires to_integer(b) == to_integer(b0) + to_integer(length) * to_integer(a0) + adler_weighted_sum(bytes + prefix, length, length);
 ensures to_integer(a % 65521u64) == adler_spec_a_u64(bytes, prefix + count, initial_a) by {
  apply(zlib_seeded_reduced_components(bytes + prefix, length, a, b, a0, b0));
  apply(integer::uint64_remainder_to_integer(a0, 65521u64));
  apply(adler_sum_nonnegative(bytes + prefix, length));
  apply(adler_residue_add_left(to_integer(a0), adler_byte_sum(bytes + prefix, length)));
  have adler_spec_a(bytes + prefix, length, to_integer(a0)) == adler_spec_a(bytes + prefix, length, to_integer(a0 % 65521u64)) by {
   reveal(adler_spec_a(bytes + prefix, length, to_integer(a0)));
   rewrite(adler_spec_a(bytes + prefix, length, to_integer(a0)), (truncating_remainder((to_integer(to_integer(a0)) + adler_byte_sum((bytes + prefix), length)), 65521) : Integer));
   reveal(adler_spec_a(bytes + prefix, length, to_integer(a0 % 65521u64)));
   rewrite(adler_spec_a(bytes + prefix, length, to_integer(a0 % 65521u64)), (truncating_remainder((to_integer(to_integer((a0 % 65521u64))) + adler_byte_sum((bytes + prefix), length)), 65521) : Integer));
   rewrite(to_integer(a0 % 65521u64), truncating_remainder(to_integer(a0), 65521)); close();
  }
  apply(adler_spec_a_bridge(bytes + prefix, length, count, to_integer(a0 % 65521u64)));
  have to_integer(a % 65521u64) == adler_spec_a_u64(bytes + prefix, count, adler_spec_a_u64(bytes, prefix, initial_a)) by {
   rewrite(adler_spec_a_u64(bytes, prefix, initial_a), to_integer(a0 % 65521u64));
   deduce(
    to_integer(a % 65521u64) == adler_spec_a(bytes + prefix, length, to_integer(a0)),
    adler_spec_a(bytes + prefix, length, to_integer(a0)) == adler_spec_a(bytes + prefix, length, to_integer(a0 % 65521u64)),
    adler_spec_a(bytes + prefix, length, to_integer(a0 % 65521u64)) == adler_spec_a_u64(bytes + prefix, count, to_integer(a0 % 65521u64))
   );
  }
  apply(adler_spec_a_concat_u64(bytes, prefix, count, initial_a));
  deduce(to_integer(a % 65521u64) == adler_spec_a_u64(bytes + prefix, count, adler_spec_a_u64(bytes, prefix, initial_a)), adler_spec_a_u64(bytes, prefix + count, initial_a) == adler_spec_a_u64(bytes + prefix, count, adler_spec_a_u64(bytes, prefix, initial_a)));
 }
 ensures to_integer(b % 65521u64) == adler_spec_b_u64(bytes, prefix + count, initial_a, initial_b) by {
  apply(zlib_seeded_reduced_components(bytes + prefix, length, a, b, a0, b0));
  apply(integer::uint64_remainder_to_integer(a0, 65521u64)); apply(integer::uint64_remainder_to_integer(b0, 65521u64));
  apply(adler_weighted_nonnegative(bytes + prefix, length));
  have length <= 2147483647 by close();
  have to_integer(a0) <= 549755879424 by deduce(to_integer(a0) <= 1500000);
  have 0 <= to_integer(length) by deduce(to_integer(0) <= to_integer(length));
  have to_integer(length) <= 2147483647 by deduce(to_integer(length) <= to_integer(2147483647));
  apply(adler_residue_seed_update(to_integer(a0), to_integer(b0), to_integer(length), adler_weighted_sum(bytes + prefix, length, length)));
  have adler_spec_b(bytes + prefix, length, to_integer(a0), to_integer(b0)) == adler_spec_b(bytes + prefix, length, to_integer(a0 % 65521u64), to_integer(b0 % 65521u64)) by {
   reveal(adler_spec_b(bytes + prefix, length, to_integer(a0), to_integer(b0)));
   rewrite(adler_spec_b(bytes + prefix, length, to_integer(a0), to_integer(b0)), (truncating_remainder((to_integer(to_integer(b0)) + (to_integer(length) * to_integer(to_integer(a0))) + adler_weighted_sum((bytes + prefix), length, length)), 65521) : Integer));
   reveal(adler_spec_b(bytes + prefix, length, to_integer(a0 % 65521u64), to_integer(b0 % 65521u64)));
   rewrite(adler_spec_b(bytes + prefix, length, to_integer(a0 % 65521u64), to_integer(b0 % 65521u64)), (truncating_remainder((to_integer(to_integer((b0 % 65521u64))) + (to_integer(length) * to_integer(to_integer((a0 % 65521u64)))) + adler_weighted_sum((bytes + prefix), length, length)), 65521) : Integer));
   rewrite(to_integer(a0 % 65521u64), truncating_remainder(to_integer(a0), 65521));
   rewrite(to_integer(b0 % 65521u64), truncating_remainder(to_integer(b0), 65521)); close();
  }
  apply(adler_spec_b_bridge(bytes + prefix, length, count, to_integer(a0 % 65521u64), to_integer(b0 % 65521u64)));
  have to_integer(b % 65521u64) == adler_spec_b_u64(bytes + prefix, count, adler_spec_a_u64(bytes, prefix, initial_a), adler_spec_b_u64(bytes, prefix, initial_a, initial_b)) by {
   rewrite(adler_spec_a_u64(bytes, prefix, initial_a), to_integer(a0 % 65521u64));
   rewrite(adler_spec_b_u64(bytes, prefix, initial_a, initial_b), to_integer(b0 % 65521u64));
   deduce(
    to_integer(b % 65521u64) == adler_spec_b(bytes + prefix, length, to_integer(a0), to_integer(b0)),
    adler_spec_b(bytes + prefix, length, to_integer(a0), to_integer(b0)) == adler_spec_b(bytes + prefix, length, to_integer(a0 % 65521u64), to_integer(b0 % 65521u64)),
    adler_spec_b(bytes + prefix, length, to_integer(a0 % 65521u64), to_integer(b0 % 65521u64)) == adler_spec_b_u64(bytes + prefix, count, to_integer(a0 % 65521u64), to_integer(b0 % 65521u64))
   );
  }
  apply(adler_spec_b_concat_u64(bytes, prefix, count, initial_a, initial_b));
  deduce(to_integer(b % 65521u64) == adler_spec_b_u64(bytes + prefix, count, adler_spec_a_u64(bytes, prefix, initial_a), adler_spec_b_u64(bytes, prefix, initial_a, initial_b)), adler_spec_b_u64(bytes, prefix + count, initial_a, initial_b) == adler_spec_b_u64(bytes + prefix, count, adler_spec_a_u64(bytes, prefix, initial_a), adler_spec_b_u64(bytes, prefix, initial_a, initial_b)));
 }
}

theorem zlib_general_components_pack_u64(bytes: uint8[], length: uint64, a: uint64, b: uint64, initial_a: Integer, initial_b: Integer) {
 requires to_integer(a % 65521u64) == adler_spec_a_u64(bytes, length, initial_a);
 requires to_integer(b % 65521u64) == adler_spec_b_u64(bytes, length, initial_a, initial_b);
 ensures to_integer((a % 65521u64) | ((b % 65521u64) << 16)) == adler_spec_checksum_u64(bytes, length, initial_a, initial_b) by {
  apply(zlib_reduced_component_bound(a));
  apply(zlib_reduced_component_bound(b));
  have to_integer(a % 65521u64) <= 65535 by deduce(to_integer(a % 65521u64) <= 65520);
  have to_integer(b % 65521u64) <= 65535 by deduce(to_integer(b % 65521u64) <= 65520);
  apply(integer::uint64_pack_uint16_to_integer(a % 65521u64, b % 65521u64));
  reveal(adler_spec_checksum_u64(bytes, length, initial_a, initial_b));
  rewrite(adler_spec_checksum_u64(bytes, length, initial_a, initial_b), (((65536 * adler_spec_b_u64(bytes, length, initial_a, initial_b)) + adler_spec_a_u64(bytes, length, initial_a)) : Integer));
  deduce(
   to_integer((a % 65521u64) | ((b % 65521u64) << 16)) == to_integer(a % 65521u64) + 65536 * to_integer(b % 65521u64),
   to_integer(a % 65521u64) == adler_spec_a_u64(bytes, length, initial_a),
   to_integer(b % 65521u64) == adler_spec_b_u64(bytes, length, initial_a, initial_b)
  );
 }
}

// One subtraction is exactly MOD when the original fast path's sum is < 2*BASE.
theorem zlib_reduce_once_below(value: uint64) {
 requires value < 65521u64;
 ensures value <= 65520u64 and to_integer(value) == to_integer(value % 65521u64) by {
  have to_integer(value) <= 65520 by deduce(to_integer(value) < 65521);
  have to_integer(value) == 0 * 65521 + to_integer(value) by deduce();
  apply(adler_residue_unique(to_integer(value), 0, to_integer(value)));
  apply(integer::uint64_remainder_to_integer(value, 65521u64)); close();
 }
}
theorem zlib_reduce_once_above(value: uint64) {
 requires 65521u64 <= value;
 requires value <= 131041u64;
 ensures to_integer(value - 65521u64) <= to_integer(65520u64) and to_integer(value - 65521u64) == to_integer(value % 65521u64) by {
  have to_integer(value - 65521u64) == to_integer(value) - to_integer(65521u64);
  have 0 <= to_integer(value - 65521u64) by deduce(65521 <= to_integer(value), to_integer(value - 65521u64) == to_integer(value) - 65521);
  have to_integer(value - 65521u64) <= 65520 by deduce(to_integer(value) <= 131041, to_integer(value - 65521u64) == to_integer(value) - 65521);
  have 0 <= to_integer(value) by deduce(65521 <= to_integer(value));
  have to_integer(value) == 1 * 65521 + to_integer(value - 65521u64) by deduce(to_integer(value - 65521u64) == to_integer(value) - 65521);
  apply(adler_residue_unique(to_integer(value), 1, to_integer(value - 65521u64)));
  apply(integer::uint64_remainder_to_integer(value, 65521u64));
  all {
   to_integer(value - 65521u64) <= to_integer(65520u64) => { close(); }
   to_integer(value - 65521u64) == to_integer(value % 65521u64) => {
    deduce(
    to_integer(value % 65521u64) == truncating_remainder(to_integer(value), 65521),
    truncating_remainder(to_integer(value), 65521) == to_integer(value - 65521u64)
   );
   }
  }
 }
}

// Exact mathematical observations of the original mask/shift seed decoding.
theorem zlib_seed_bounds(word: uint64) {
 requires zlib_seed_a(word) <= 65520u64;
 requires zlib_seed_b(word) <= 65520u64;
 ensures 0 <= to_integer(zlib_seed_a(word)) and to_integer(zlib_seed_a(word)) <= 65520 and
         0 <= to_integer(zlib_seed_b(word)) and to_integer(zlib_seed_b(word)) <= 65520 by {
  close();
 }
}

// The fast path adds the already-reduced A into B. Residue composition
// connects that order of operations to the shared one-byte specification.
theorem zlib_one_seeded_components(bytes: uint8[], initial_a: Integer, initial_b: Integer, a: uint64, b: uint64) {
 requires 0 <= initial_a;
 requires 0 <= initial_b;
 requires a <= 65520u64;
 requires b <= 65520u64;
 requires to_integer(a) == truncating_remainder(initial_a + zlib_byte_integer(bytes[0]), 65521);
 requires to_integer(b) == truncating_remainder(initial_b + to_integer(a), 65521);
 ensures to_integer(a | (b << 16)) == adler_spec_checksum(bytes, 1, initial_a, initial_b) by {
  apply(adler_sum_empty(bytes, 0)); apply(zlib_component_step(bytes, 0));
  have adler_byte_sum(bytes, 1) == zlib_byte_integer(bytes[0]) by deduce(adler_byte_sum(bytes, 1) == adler_byte_sum(bytes, 0) + zlib_byte_integer(bytes[0]), adler_byte_sum(bytes, 0) == 0);
  have adler_weighted_sum(bytes, 1, 1) == zlib_byte_integer(bytes[0]) by deduce(adler_weighted_sum(bytes, 1, 1) == adler_weighted_sum(bytes, 0, 0) + adler_byte_sum(bytes, 1), adler_weighted_sum(bytes, 0, 0) == 0, adler_byte_sum(bytes, 1) == zlib_byte_integer(bytes[0]));
  apply(adler_byte_bounds(bytes[0])); apply(zlib_byte_integer_identity(bytes[0]));
  have 0 <= initial_a + zlib_byte_integer(bytes[0]) by deduce(0 <= initial_a, 0 <= to_integer(bytes[0] as int32), zlib_byte_integer(bytes[0]) == to_integer(bytes[0] as int32));
  apply(adler_residue_add_left(initial_a + zlib_byte_integer(bytes[0]), initial_b));
  have (initial_a + zlib_byte_integer(bytes[0])) + initial_b == initial_b + initial_a + zlib_byte_integer(bytes[0]) by deduce();
  have truncating_remainder(initial_a + zlib_byte_integer(bytes[0]), 65521) + initial_b == initial_b + to_integer(a) by { rewrite(truncating_remainder(initial_a + zlib_byte_integer(bytes[0]), 65521), to_integer(a)); deduce(); }
  have adler_spec_a(bytes, 1, initial_a) == to_integer(a) by {
   reveal(adler_spec_a(bytes, 1, initial_a));
   rewrite(adler_spec_a(bytes, 1, initial_a), (truncating_remainder((to_integer(initial_a) + adler_byte_sum(bytes, 1)), 65521) : Integer)); rewrite(adler_byte_sum(bytes, 1), zlib_byte_integer(bytes[0])); rewrite(to_integer(a), truncating_remainder(initial_a + zlib_byte_integer(bytes[0]), 65521)); close();
  }
  have adler_spec_b(bytes, 1, initial_a, initial_b) == to_integer(b) by {
   reveal(adler_spec_b(bytes, 1, initial_a, initial_b));
   rewrite(adler_spec_b(bytes, 1, initial_a, initial_b), (truncating_remainder((to_integer(initial_b) + (to_integer(1) * to_integer(initial_a)) + adler_weighted_sum(bytes, 1, 1)), 65521) : Integer)); rewrite(adler_weighted_sum(bytes, 1, 1), zlib_byte_integer(bytes[0]));
   rewrite(initial_b + to_integer(1) * initial_a + zlib_byte_integer(bytes[0]), (initial_a + zlib_byte_integer(bytes[0])) + initial_b);
   rewrite(truncating_remainder((initial_a + zlib_byte_integer(bytes[0])) + initial_b, 65521), truncating_remainder(truncating_remainder(initial_a + zlib_byte_integer(bytes[0]), 65521) + initial_b, 65521));
   rewrite(truncating_remainder(initial_a + zlib_byte_integer(bytes[0]), 65521) + initial_b, initial_b + to_integer(a)); rewrite(to_integer(b), truncating_remainder(initial_b + to_integer(a), 65521)); close();
  }
  have a <= 65535u64 by deduce(a <= 65520u64);
  have b <= 65535u64 by deduce(b <= 65520u64);
  apply(integer::uint64_pack_uint16_to_integer(a, b)); reveal(adler_spec_checksum(bytes, 1, initial_a, initial_b)); rewrite(adler_spec_checksum(bytes, 1, initial_a, initial_b), (((65536 * adler_spec_b(bytes, 1, initial_a, initial_b)) + adler_spec_a(bytes, 1, initial_a)) : Integer));
  deduce(to_integer(a | (b << 16)) == to_integer(a) + 65536 * to_integer(b), adler_spec_a(bytes, 1, initial_a) == to_integer(a), adler_spec_b(bytes, 1, initial_a, initial_b) == to_integer(b));
 }
}

// A scalar short-path prefix fits the existing checked NMAX recurrence.
theorem zlib_short_count_limit(n: int32) {
 requires n <= 14;
 ensures n < 5552 by { deduce(n <= 14); }
}

// The actual C return word can seed another native call with the same state.
theorem zlib_canonical_pack(a: uint64, b: uint64) {
 requires a <= 65520u64;
 requires b <= 65520u64;
 ensures zlib_seed_a(a | (b << 16)) == a and zlib_seed_b(a | (b << 16)) == b by {
  have a <= 65535u64 by deduce(a <= 65520u64);
  have b <= 65535u64 by deduce(b <= 65520u64);
  apply(integer::uint64_unpack_uint16_low(a, b)); apply(integer::uint64_unpack_uint16_high(a, b));
  reveal(zlib_seed_a(a | (b << 16)));
  rewrite(zlib_seed_a(a | (b << 16)), ((((a | (b << 16)) as uint64) & 65535u64) as uint64)); reveal(zlib_seed_b(a | (b << 16))); rewrite(zlib_seed_b(a | (b << 16)), (((((a | (b << 16)) as uint64) >> 16) & 65535u64) as uint64)); close();
 }
 ensures zlib_seed_a(a | (b << 16)) <= 65520u64 and zlib_seed_b(a | (b << 16)) <= 65520u64 and (a | (b << 16)) <= 4294967295u64 by {
  have a <= 65535u64 by deduce(a <= 65520u64);
  have b <= 65535u64 by deduce(b <= 65520u64);
  apply(integer::uint64_unpack_uint16_low(a, b)); apply(integer::uint64_unpack_uint16_high(a, b));
  reveal(zlib_seed_a(a | (b << 16)));
  rewrite(zlib_seed_a(a | (b << 16)), ((((a | (b << 16)) as uint64) & 65535u64) as uint64)); reveal(zlib_seed_b(a | (b << 16))); rewrite(zlib_seed_b(a | (b << 16)), (((((a | (b << 16)) as uint64) >> 16) & 65535u64) as uint64));
  apply(integer::uint64_pack_uint16_to_integer(a, b));
  have to_integer(a | (b << 16)) <= to_integer(4294967295u64) by deduce(to_integer(a | (b << 16)) == to_integer(a) + 65536 * to_integer(b), to_integer(a) <= 65520, to_integer(b) <= 65520);
  close();
 }
}

// A checked checksum result carries exactly the canonical state required by
// the next C call. The uint64 observation is injective, including bit 31.
theorem zlib_packed_integer_seed(word: uint64, a: Integer, b: Integer) {
 requires a >= 0; requires a <= 65520;
 requires b >= 0; requires b <= 65520;
 requires to_integer(word) == a + 65536 * b;
 ensures zlib_seed_a(word) <= 65520u64 and zlib_seed_b(word) <= 65520u64 and
         to_integer(zlib_seed_a(word)) == a and to_integer(zlib_seed_b(word)) == b by {
  have a <= 18446744073709551615 by deduce(a <= 65520);
  have b <= 18446744073709551615 by deduce(b <= 65520);
  apply(integer::to_uint64_round_trip(a)); apply(integer::to_uint64_round_trip(b));
  have to_integer(to_uint64(a)) <= to_integer(65520u64) by deduce(to_integer(to_uint64(a)) == a, a <= 65520);
  have to_integer(to_uint64(b)) <= to_integer(65520u64) by deduce(to_integer(to_uint64(b)) == b, b <= 65520);
  apply(zlib_canonical_pack(to_uint64(a), to_uint64(b)));
  have to_uint64(a) <= 65535u64;
  have to_uint64(b) <= 65535u64;
  apply(integer::uint64_pack_uint16_to_integer(to_uint64(a), to_uint64(b)));
  have to_integer(word) == to_integer((to_uint64(a) | (to_uint64(b) << 16))) by {
   rewrite(to_integer((to_uint64(a) | (to_uint64(b) << 16))), to_integer(to_uint64(a)) + 65536 * to_integer(to_uint64(b)));
   rewrite(to_integer(to_uint64(a)), a);
   rewrite(to_integer(to_uint64(b)), b);
   close();
  }
  have zlib_seed_a(word) <= 65520u64 by { rewrite(word, (to_uint64(a) | (to_uint64(b) << 16))); close(); }
  have zlib_seed_b(word) <= 65520u64 by { rewrite(word, (to_uint64(a) | (to_uint64(b) << 16))); close(); }
  have to_integer(zlib_seed_a(word)) == a by { rewrite(word, (to_uint64(a) | (to_uint64(b) << 16))); rewrite(zlib_seed_a((to_uint64(a) | (to_uint64(b) << 16))), to_uint64(a)); close(); }
  have to_integer(zlib_seed_b(word)) == b by { rewrite(word, (to_uint64(a) | (to_uint64(b) << 16))); rewrite(zlib_seed_b((to_uint64(a) | (to_uint64(b) << 16))), to_uint64(b)); close(); }
  close();
 }
}

// Recover the next native seed from the first call's shared-spec checksum.
theorem zlib_checksum_seed_u64(bytes: uint8[], length: uint64, word: uint64, initial_a: Integer, initial_b: Integer) {
 requires 0 <= initial_a;
 requires initial_a <= 65520;
 requires 0 <= initial_b;
 requires to_integer(word) == adler_spec_checksum_u64(bytes, length, initial_a, initial_b);
 ensures zlib_seed_a(word) <= 65520u64 and zlib_seed_b(word) <= 65520u64 and
         to_integer(zlib_seed_a(word)) == adler_spec_a_u64(bytes, length, initial_a) and
         to_integer(zlib_seed_b(word)) == adler_spec_b_u64(bytes, length, initial_a, initial_b) by {
  apply(adler_spec_a_canonical_u64(bytes, length, initial_a));
  apply(adler_spec_b_canonical_u64(bytes, length, initial_a, initial_b));
  reveal(adler_spec_checksum_u64(bytes, length, initial_a, initial_b));
  have to_integer(word) == adler_spec_a_u64(bytes, length, initial_a) + 65536 * adler_spec_b_u64(bytes, length, initial_a, initial_b) by deduce(
   to_integer(word) == adler_spec_checksum_u64(bytes, length, initial_a, initial_b),
   adler_spec_checksum_u64(bytes, length, initial_a, initial_b) == 65536 * adler_spec_b_u64(bytes, length, initial_a, initial_b) + adler_spec_a_u64(bytes, length, initial_a)
  );
  have adler_spec_a_u64(bytes, length, initial_a) >= 0 by deduce(0 <= adler_spec_a_u64(bytes, length, initial_a));
  have adler_spec_b_u64(bytes, length, initial_a, initial_b) >= 0 by deduce(0 <= adler_spec_b_u64(bytes, length, initial_a, initial_b));
  apply(zlib_packed_integer_seed(word, adler_spec_a_u64(bytes, length, initial_a), adler_spec_b_u64(bytes, length, initial_a, initial_b))); close();
 }
}

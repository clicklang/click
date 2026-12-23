import click::integer;
import click::rust::slice;

verifying "../../vendor/adler2-2.0.1/src/lib.rs";

theorem adler_helper_byte_observation(value: uint8) {
 ensures to_integer((value as u32)) == to_integer((value as i32)) by {
  have 0 <= (value as i32);
  have (value as i32) <= 255;
  deduce(0 <= to_integer((value as i32)), to_integer((value as i32)) <= 255);
 }
}

impl adler2::algo::U32X4 {
    fn from(bytes: &[u8]) -> adler2::algo::U32X4 {
        requires bytes.len() >= 4u64;
        views bytes[0..4];
        ensures result.0[0] == bytes[0];
        ensures result.0[1] == bytes[1];
        ensures result.0[2] == bytes[2];
        ensures result.0[3] == bytes[3];
        ensures result.0[0] <= 255u32;
        ensures result.0[1] <= 255u32;
        ensures result.0[2] <= 255u32;
        ensures result.0[3] <= 255u32;
        ensures 0 <= to_integer(result.0[0]);
        ensures to_integer(result.0[0]) <= 255;
        ensures 0 <= to_integer(result.0[1]);
        ensures to_integer(result.0[1]) <= 255;
        ensures 0 <= to_integer(result.0[2]);
        ensures to_integer(result.0[2]) <= 255;
        ensures 0 <= to_integer(result.0[3]);
        ensures to_integer(result.0[3]) <= 255;
        ensures to_integer(result.0[0]) == old(to_integer((bytes[0] as i32)));
        ensures to_integer(result.0[1]) == old(to_integer((bytes[1] as i32)));
        ensures to_integer(result.0[2]) == old(to_integer((bytes[2] as i32)));
        ensures to_integer(result.0[3]) == old(to_integer((bytes[3] as i32)));
    } by {
        apply(adler_helper_byte_observation(bytes[0]));
        apply(adler_helper_byte_observation(bytes[1]));
        apply(adler_helper_byte_observation(bytes[2]));
        apply(adler_helper_byte_observation(bytes[3]));
        // The aggregate stores use fresh storage. Read the bound result at return.
        step_until(function.exit);
        have result.0[0] == old((bytes[0] as u32));
        have to_integer(result.0[0]) == old(to_integer((bytes[0] as i32))) by { rewrite(result.0[0], old((bytes[0] as u32))); close(); }
        have result.0[1] == old((bytes[1] as u32));
        have to_integer(result.0[1]) == old(to_integer((bytes[1] as i32))) by { rewrite(result.0[1], old((bytes[1] as u32))); close(); }
        have result.0[2] == old((bytes[2] as u32));
        have to_integer(result.0[2]) == old(to_integer((bytes[2] as i32))) by { rewrite(result.0[2], old((bytes[2] as u32))); close(); }
        have result.0[3] == old((bytes[3] as u32));
        have to_integer(result.0[3]) == old(to_integer((bytes[3] as i32))) by { rewrite(result.0[3], old((bytes[3] as u32))); close(); }
        // Establish the byte ranges independently of the ensures clauses, then
        // close from those checked witnesses so false bounds fail without search.
        have 255u32 >= result.0[0];
        have to_integer(result.0[0]) >= 0;
        have 255 >= to_integer(result.0[0]);
        have 255u32 >= result.0[1];
        have to_integer(result.0[1]) >= 0;
        have 255 >= to_integer(result.0[1]);
        have 255u32 >= result.0[2];
        have to_integer(result.0[2]) >= 0;
        have 255 >= to_integer(result.0[2]);
        have 255u32 >= result.0[3];
        have to_integer(result.0[3]) >= 0;
        have 255 >= to_integer(result.0[3]);
        deduce(
            result.0[0] == old((bytes[0] as u32)),
            to_integer(result.0[0]) == old(to_integer((bytes[0] as i32))),
            255u32 >= result.0[0],
            to_integer(result.0[0]) >= 0,
            255 >= to_integer(result.0[0]),
            result.0[1] == old((bytes[1] as u32)),
            to_integer(result.0[1]) == old(to_integer((bytes[1] as i32))),
            255u32 >= result.0[1],
            to_integer(result.0[1]) >= 0,
            255 >= to_integer(result.0[1]),
            result.0[2] == old((bytes[2] as u32)),
            to_integer(result.0[2]) == old(to_integer((bytes[2] as i32))),
            255u32 >= result.0[2],
            to_integer(result.0[2]) >= 0,
            255 >= to_integer(result.0[2]),
            result.0[3] == old((bytes[3] as u32)),
            to_integer(result.0[3]) == old(to_integer((bytes[3] as i32))),
            255u32 >= result.0[3],
            to_integer(result.0[3]) >= 0,
            255 >= to_integer(result.0[3])
        );
    }
}

impl AddAssign<adler2::algo::U32X4> for adler2::algo::U32X4 {
    fn add_assign(&mut self, other: adler2::algo::U32X4) {
        requires to_integer(self.0[0]) + to_integer(other.0[0]) <= 4294967295;
        requires to_integer(self.0[1]) + to_integer(other.0[1]) <= 4294967295;
        requires to_integer(self.0[2]) + to_integer(other.0[2]) <= 4294967295;
        requires to_integer(self.0[3]) + to_integer(other.0[3]) <= 4294967295;
        owns self.0[0..4];
        ensures to_integer(self.0[0]) == to_integer(old(self.0[0]) + other.0[0]);
        ensures to_integer(self.0[1]) == to_integer(old(self.0[1]) + other.0[1]);
        ensures to_integer(self.0[2]) == to_integer(old(self.0[2]) + other.0[2]);
        ensures to_integer(self.0[3]) == to_integer(old(self.0[3]) + other.0[3]);
        ensures to_integer(self.0[0]) == to_integer(old(self.0[0])) + to_integer(other.0[0]);
        ensures 0 <= to_integer(self.0[0]);
        ensures to_integer(self.0[1]) == to_integer(old(self.0[1])) + to_integer(other.0[1]);
        ensures 0 <= to_integer(self.0[1]);
        ensures to_integer(self.0[2]) == to_integer(old(self.0[2])) + to_integer(other.0[2]);
        ensures 0 <= to_integer(self.0[2]);
        ensures to_integer(self.0[3]) == to_integer(old(self.0[3])) + to_integer(other.0[3]);
        ensures 0 <= to_integer(self.0[3]);
    } by {
        have self.0[0] <= 4294967295u32 - other.0[0] by { deduce(to_integer(self.0[0]) + to_integer(other.0[0]) <= 4294967295); }
        have self.0[1] <= 4294967295u32 - other.0[1] by { deduce(to_integer(self.0[1]) + to_integer(other.0[1]) <= 4294967295); }
        have self.0[2] <= 4294967295u32 - other.0[2] by { deduce(to_integer(self.0[2]) + to_integer(other.0[2]) <= 4294967295); }
        have self.0[3] <= 4294967295u32 - other.0[3] by { deduce(to_integer(self.0[3]) + to_integer(other.0[3]) <= 4294967295); }
    }
}

impl RemAssign<u32> for adler2::algo::U32X4 {
    fn rem_assign(&mut self, quotient: u32) {
        requires quotient != 0u32;
        owns self.0[0..4];
        ensures self.0[0] == old(self.0[0]) % quotient;
        ensures self.0[1] == old(self.0[1]) % quotient;
        ensures self.0[2] == old(self.0[2]) % quotient;
        ensures self.0[3] == old(self.0[3]) % quotient;
        ensures to_integer(self.0[0]) == truncating_remainder(to_integer(old(self.0[0])), to_integer(quotient));
        ensures to_integer(self.0[1]) == truncating_remainder(to_integer(old(self.0[1])), to_integer(quotient));
        ensures to_integer(self.0[2]) == truncating_remainder(to_integer(old(self.0[2])), to_integer(quotient));
        ensures to_integer(self.0[3]) == truncating_remainder(to_integer(old(self.0[3])), to_integer(quotient));
        ensures self.0[0] < quotient;
        ensures 0 <= to_integer(self.0[0]);
        ensures to_integer(self.0[0]) < to_integer(quotient);
        ensures self.0[1] < quotient;
        ensures 0 <= to_integer(self.0[1]);
        ensures to_integer(self.0[1]) < to_integer(quotient);
        ensures self.0[2] < quotient;
        ensures 0 <= to_integer(self.0[2]);
        ensures to_integer(self.0[2]) < to_integer(quotient);
        ensures self.0[3] < quotient;
        ensures 0 <= to_integer(self.0[3]);
        ensures to_integer(self.0[3]) < to_integer(quotient);
        ensures old(self.0[0]) < quotient implies self.0[0] == old(self.0[0]);
        ensures old(self.0[1]) < quotient implies self.0[1] == old(self.0[1]);
        ensures old(self.0[2]) < quotient implies self.0[2] == old(self.0[2]);
        ensures old(self.0[3]) < quotient implies self.0[3] == old(self.0[3]);
    } by {
        apply(integer::uint32_remainder_to_integer(self.0[0], quotient));
        apply(integer::uint32_remainder_to_integer(self.0[1], quotient));
        apply(integer::uint32_remainder_to_integer(self.0[2], quotient));
        apply(integer::uint32_remainder_to_integer(self.0[3], quotient));
        step_until(function.exit);
        have self.0[0] == old(self.0[0]) % quotient;
        have to_integer(self.0[0]) == truncating_remainder(to_integer(old(self.0[0])), to_integer(quotient)) by {
            rewrite(self.0[0], old(self.0[0]) % quotient);
            close();
        }
        have self.0[1] == old(self.0[1]) % quotient;
        have to_integer(self.0[1]) == truncating_remainder(to_integer(old(self.0[1])), to_integer(quotient)) by {
            rewrite(self.0[1], old(self.0[1]) % quotient);
            close();
        }
        have self.0[2] == old(self.0[2]) % quotient;
        have to_integer(self.0[2]) == truncating_remainder(to_integer(old(self.0[2])), to_integer(quotient)) by {
            rewrite(self.0[2], old(self.0[2]) % quotient);
            close();
        }
        have self.0[3] == old(self.0[3]) % quotient;
        have to_integer(self.0[3]) == truncating_remainder(to_integer(old(self.0[3])), to_integer(quotient)) by {
            rewrite(self.0[3], old(self.0[3]) % quotient);
            close();
        }
        apply(integer::uint32_rem_lt_of_ne_zero(old(self.0[0]), quotient));
        have self.0[0] < quotient;
        apply(integer::uint32_rem_lt_of_ne_zero(old(self.0[1]), quotient));
        have self.0[1] < quotient;
        apply(integer::uint32_rem_lt_of_ne_zero(old(self.0[2]), quotient));
        have self.0[2] < quotient;
        apply(integer::uint32_rem_lt_of_ne_zero(old(self.0[3]), quotient));
        have self.0[3] < quotient;
        have old(self.0[0]) < quotient implies self.0[0] == old(self.0[0]) by {
            if old(self.0[0]) < quotient {
                apply(integer::uint32_rem_eq_self_of_lt(old(self.0[0]), quotient));
                close();
            } else { close(); }
        }
        have old(self.0[1]) < quotient implies self.0[1] == old(self.0[1]) by {
            if old(self.0[1]) < quotient {
                apply(integer::uint32_rem_eq_self_of_lt(old(self.0[1]), quotient));
                close();
            } else { close(); }
        }
        have old(self.0[2]) < quotient implies self.0[2] == old(self.0[2]) by {
            if old(self.0[2]) < quotient {
                apply(integer::uint32_rem_eq_self_of_lt(old(self.0[2]), quotient));
                close();
            } else { close(); }
        }
        have old(self.0[3]) < quotient implies self.0[3] == old(self.0[3]) by {
            if old(self.0[3]) < quotient {
                apply(integer::uint32_rem_eq_self_of_lt(old(self.0[3]), quotient));
                close();
            } else { close(); }
        }
        close();
    }
}

impl MulAssign<u32> for adler2::algo::U32X4 {
    fn mul_assign(&mut self, rhs: u32) {
        requires rhs == 0u32 or self.0[0] <= 4294967295u32 / rhs;
        requires rhs == 0u32 or self.0[1] <= 4294967295u32 / rhs;
        requires rhs == 0u32 or self.0[2] <= 4294967295u32 / rhs;
        requires rhs == 0u32 or self.0[3] <= 4294967295u32 / rhs;
        owns self.0[0..4];
        ensures to_integer(self.0[0]) == to_integer(old(self.0[0]) * rhs);
        ensures to_integer(self.0[1]) == to_integer(old(self.0[1]) * rhs);
        ensures to_integer(self.0[2]) == to_integer(old(self.0[2]) * rhs);
        ensures to_integer(self.0[3]) == to_integer(old(self.0[3]) * rhs);
        ensures to_integer(self.0[0]) == to_integer(old(self.0[0])) * to_integer(rhs);
        ensures 0 <= to_integer(self.0[0]);
        ensures to_integer(self.0[0]) <= 4294967295;
        ensures to_integer(self.0[1]) == to_integer(old(self.0[1])) * to_integer(rhs);
        ensures 0 <= to_integer(self.0[1]);
        ensures to_integer(self.0[1]) <= 4294967295;
        ensures to_integer(self.0[2]) == to_integer(old(self.0[2])) * to_integer(rhs);
        ensures 0 <= to_integer(self.0[2]);
        ensures to_integer(self.0[2]) <= 4294967295;
        ensures to_integer(self.0[3]) == to_integer(old(self.0[3])) * to_integer(rhs);
        ensures 0 <= to_integer(self.0[3]);
        ensures to_integer(self.0[3]) <= 4294967295;
    } by {
        step_until(function.exit);
        apply(integer::uint32_multiply_to_integer(old(self.0[0]), rhs));
        apply(integer::uint32_multiply_to_integer(old(self.0[1]), rhs));
        apply(integer::uint32_multiply_to_integer(old(self.0[2]), rhs));
        apply(integer::uint32_multiply_to_integer(old(self.0[3]), rhs));
        close();
    }
}


import click::integer;

// Shared Adler-32 specification over a logical byte retained_state.
// The caller supplies a nonnegative signed-range length and canonical seeds.
// These are mathematical lemmas; neither implementation's result is assumed.

function adler_byte_sum(bytes: uint8[], end: int32) -> Integer {
 (0..end).fold(0, |acc, k| { acc + to_integer(bytes[k] as int32) })
}
function adler_weighted_sum(bytes: uint8[], end: int32, weight_end: int32) -> Integer {
 (0..end).fold(0, |acc, k| {
  acc + (to_integer(weight_end) - to_integer(k)) * to_integer(bytes[k] as int32)
 })
}
function adler_spec_a(bytes: uint8[], length: int32, a0: Integer) -> Integer {
 truncating_remainder(a0 + adler_byte_sum(bytes, length), 65521)
}
function adler_spec_b(bytes: uint8[], length: int32, a0: Integer, b0: Integer) -> Integer {
 truncating_remainder(b0 + to_integer(length) * a0 + adler_weighted_sum(bytes, length, length), 65521)
}
theorem adler_sum_empty(bytes: uint8[], weight_end: int32) {
 ensures adler_byte_sum(bytes, 0) == 0 by { reveal(adler_byte_sum(bytes, 0)); close(); }
 ensures adler_weighted_sum(bytes, 0, weight_end) == 0 by { reveal(adler_weighted_sum(bytes, 0, weight_end)); close(); }
}

theorem adler_sum_append(bytes: uint8[], n: int32) {
 requires 0 < n;
 ensures adler_byte_sum(bytes, n) == adler_byte_sum(bytes, n - 1) + to_integer(bytes[n - 1] as int32) by {
  have 0 <= to_integer(n - 1) by { deduce(0 < n); }
  have to_integer(n - 1) < 2147483647 by { deduce(0 < n); }
  reveal(adler_byte_sum(bytes, n));
  close();
 }
}
theorem adler_weighted_append(bytes: uint8[], n: int32, weight_end: int32) {
 requires 0 < n;
 ensures adler_weighted_sum(bytes, n, weight_end) == adler_weighted_sum(bytes, n - 1, weight_end) + (to_integer(weight_end) - to_integer(n - 1)) * to_integer(bytes[n - 1] as int32) by {
  have 0 <= to_integer(n - 1) by { deduce(0 < n); }
  have to_integer(n - 1) < 2147483647 by { deduce(0 < n); }
  reveal(adler_weighted_sum(bytes, n, weight_end));
  close();
 }
}

theorem adler_weight_shift(bytes: uint8[], n: int32, w0: int32, w1: int32) {
 requires 0 <= n;
 ensures adler_weighted_sum(bytes, n, w1) - adler_weighted_sum(bytes, n, w0) == (to_integer(w1) - to_integer(w0)) * adler_byte_sum(bytes, n) by {
  let ih = induct(n);
  if n <= 0 {
   reveal(adler_weighted_sum(bytes, n, w1));
   reveal(adler_weighted_sum(bytes, n, w0));
   reveal(adler_byte_sum(bytes, n));
   have adler_weighted_sum(bytes, n, w1) == 0 by { close(); }
   have adler_weighted_sum(bytes, n, w0) == 0 by { close(); }
   have adler_byte_sum(bytes, n) == 0 by { close(); }
   deduce(adler_weighted_sum(bytes, n, w1) == 0, adler_weighted_sum(bytes, n, w0) == 0, adler_byte_sum(bytes, n) == 0);
  } else {
   have 0 < n by { close(); }
   have 0 <= to_integer(n - 1) by { deduce(0 < n); }
   have to_integer(n - 1) < to_integer(n) by { deduce(0 < n); }
   have to_integer(n - 1) < 2147483647 by { deduce(0 < n); }
   have defined(n - 1) by { deduce(0 < n); }
   apply(ih(n - 1));
   apply(adler_weighted_append(bytes, n, w1));
   apply(adler_weighted_append(bytes, n, w0));
   apply(adler_sum_append(bytes, n));
   rewrite(adler_weighted_sum(bytes, n, w1), adler_weighted_sum(bytes, n - 1, w1) + (to_integer(w1) - to_integer(n - 1)) * to_integer(bytes[n - 1] as int32));
   rewrite(adler_weighted_sum(bytes, n, w0), adler_weighted_sum(bytes, n - 1, w0) + (to_integer(w0) - to_integer(n - 1)) * to_integer(bytes[n - 1] as int32));
   rewrite(adler_byte_sum(bytes, n), adler_byte_sum(bytes, n - 1) + to_integer(bytes[n - 1] as int32));
   have (adler_weighted_sum(bytes, n - 1, w1) + (to_integer(w1) - to_integer(n - 1)) * to_integer(bytes[n - 1] as int32)) - (adler_weighted_sum(bytes, n - 1, w0) + (to_integer(w0) - to_integer(n - 1)) * to_integer(bytes[n - 1] as int32)) == (adler_weighted_sum(bytes, n - 1, w1) - adler_weighted_sum(bytes, n - 1, w0)) + (to_integer(w1) - to_integer(w0)) * to_integer(bytes[n - 1] as int32) by {
    deduce();
   }
   rewrite((adler_weighted_sum(bytes, n - 1, w1) + (to_integer(w1) - to_integer(n - 1)) * to_integer(bytes[n - 1] as int32)) - (adler_weighted_sum(bytes, n - 1, w0) + (to_integer(w0) - to_integer(n - 1)) * to_integer(bytes[n - 1] as int32)), (adler_weighted_sum(bytes, n - 1, w1) - adler_weighted_sum(bytes, n - 1, w0)) + (to_integer(w1) - to_integer(w0)) * to_integer(bytes[n - 1] as int32));
   rewrite(adler_weighted_sum(bytes, n - 1, w1) - adler_weighted_sum(bytes, n - 1, w0), (to_integer(w1) - to_integer(w0)) * adler_byte_sum(bytes, n - 1));
   apply(integer::multiply_add_left(to_integer(w1) - to_integer(w0), adler_byte_sum(bytes, n - 1), to_integer(bytes[n - 1] as int32)));
   deduce((to_integer(w1) - to_integer(w0)) * (adler_byte_sum(bytes, n - 1) + to_integer(bytes[n - 1] as int32)) == (to_integer(w1) - to_integer(w0)) * adler_byte_sum(bytes, n - 1) + (to_integer(w1) - to_integer(w0)) * to_integer(bytes[n - 1] as int32));
  }
 }
}

theorem adler_weighted_prefix_step(bytes: uint8[], n: int32) {
 requires 0 < n;
 ensures adler_weighted_sum(bytes, n, n) == adler_weighted_sum(bytes, n - 1, n - 1) + adler_byte_sum(bytes, n) by {
  have 0 <= to_integer(n - 1) by { deduce(0 < n); }
  have defined(n - 1) by { deduce(0 < n); }
  have to_integer(n - 1) == to_integer(n) - to_integer(1);
  have to_integer(n) - to_integer(n - 1) == 1 by { deduce(to_integer(n - 1) == to_integer(n) - to_integer(1)); }
  apply(adler_weight_shift(bytes, n - 1, n - 1, n));
  have adler_byte_sum(bytes, n - 1) == (to_integer(n) - to_integer(n - 1)) * adler_byte_sum(bytes, n - 1) by {
   rewrite(to_integer(n) - to_integer(n - 1), 1);
   deduce();
  }
  have adler_weighted_sum(bytes, n - 1, n) == adler_weighted_sum(bytes, n - 1, n - 1) + adler_byte_sum(bytes, n - 1) by {
   rewrite(adler_byte_sum(bytes, n - 1), (to_integer(n) - to_integer(n - 1)) * adler_byte_sum(bytes, n - 1));
   deduce(adler_weighted_sum(bytes, n - 1, n) - adler_weighted_sum(bytes, n - 1, n - 1) == (to_integer(n) - to_integer(n - 1)) * adler_byte_sum(bytes, n - 1), to_integer(n) - to_integer(n - 1) == 1);
  }
  apply(adler_weighted_append(bytes, n, n));
  apply(adler_sum_append(bytes, n));
  rewrite(adler_weighted_sum(bytes, n, n), adler_weighted_sum(bytes, n - 1, n) + (to_integer(n) - to_integer(n - 1)) * to_integer(bytes[n - 1] as int32));
  rewrite(adler_weighted_sum(bytes, n - 1, n), adler_weighted_sum(bytes, n - 1, n - 1) + adler_byte_sum(bytes, n - 1));
  rewrite(to_integer(n) - to_integer(n - 1), 1);
  rewrite(adler_byte_sum(bytes, n), adler_byte_sum(bytes, n - 1) + to_integer(bytes[n - 1] as int32));
  deduce();
 }
}

theorem adler_byte_bounds(value: uint8) {
 ensures 0 <= to_integer(value as int32) by {
  have 0 <= value as int32 by { close(); }
  close();
 }
 ensures to_integer(value as int32) <= 255 by {
  have value as int32 <= 255 by { close(); }
  close();
 }
}


theorem adler_sum_nonnegative(bytes: uint8[], n: int32) {
 requires 0 <= n;
 ensures 0 <= adler_byte_sum(bytes, n) by {
  let ih = induct(n);
  if n <= 0 {
   have n == 0 by deduce(0 <= n, n <= 0);
   rewrite(n, 0);
   apply(adler_sum_empty(bytes, 0));
   rewrite(adler_byte_sum(bytes, 0), 0);
   deduce();
  } else {
   have 0 < n by { close(); }
   have 0 <= to_integer(n - 1) by { deduce(0 < n); }
   have to_integer(n - 1) < to_integer(n) by { deduce(0 < n); }
   have defined(n - 1) by { deduce(0 < n); }
   apply(ih(n - 1));
   apply(adler_byte_bounds(bytes[n - 1]));
   apply(adler_sum_append(bytes, n));
   rewrite(adler_byte_sum(bytes, n), adler_byte_sum(bytes, n - 1) + to_integer(bytes[n - 1] as int32));
   deduce(0 <= adler_byte_sum(bytes, n - 1), 0 <= to_integer(bytes[n - 1] as int32));
  }
 }
}
theorem adler_weighted_nonnegative(bytes: uint8[], n: int32) {
 requires 0 <= n;
 ensures 0 <= adler_weighted_sum(bytes, n, n) by {
  let ih = induct(n);
  if n <= 0 {
   have n == 0 by deduce(0 <= n, n <= 0);
   rewrite(n, 0);
   apply(adler_sum_empty(bytes, 0));
   rewrite(adler_weighted_sum(bytes, 0, 0), 0);
   deduce();
  } else {
   have 0 < n by { close(); }
   have 0 <= to_integer(n - 1) by { deduce(0 < n); }
   have to_integer(n - 1) < to_integer(n) by { deduce(0 < n); }
   have defined(n - 1) by { deduce(0 < n); }
   apply(ih(n - 1));
   apply(adler_sum_nonnegative(bytes, n));
   apply(adler_weighted_prefix_step(bytes, n));
   rewrite(adler_weighted_sum(bytes, n, n), adler_weighted_sum(bytes, n - 1, n - 1) + adler_byte_sum(bytes, n));
   deduce(0 <= adler_weighted_sum(bytes, n - 1, n - 1), 0 <= adler_byte_sum(bytes, n));
  }
 }
}

theorem adler_residue_unique(n: Integer, q: Integer, r: Integer) {
 requires 0 <= n;
 requires n == q * 65521 + r;
 requires 0 <= r;
 requires r <= 65520;
 ensures truncating_remainder(n, 65521) == r by {
  if q < 0 {
   have q <= -1 by { deduce(q < 0); }
   have n <= -1 by { deduce(n == q * 65521 + r, q <= -1, r <= 65520); }
   have not (0 <= n) by { deduce(n <= -1); }
   close();
  } else {
   have 0 <= q by { deduce(not (q < 0)); }
   have q * 65521 <= n by { deduce(n == q * 65521 + r, 0 <= r); }
   have n < (q + 1) * 65521 by { deduce(n == q * 65521 + r, r <= 65520); }
   have 0 < q + 1 by { deduce(0 <= q); }
   apply(integer::positive_divisor_quotient_lower(n, 65521, q));
   apply(integer::positive_divisor_quotient_strict_upper(n, 65521, q + 1));
   have truncating_quotient(n, 65521) == q by { deduce(q <= truncating_quotient(n, 65521), truncating_quotient(n, 65521) < q + 1); }
   apply(integer::truncation_identity(n, 65521));
   deduce(n == q * 65521 + r, n == truncating_quotient(n, 65521) * 65521 + truncating_remainder(n, 65521), truncating_quotient(n, 65521) == q);
  }
 }
}

theorem adler_residue_add(n: Integer, m: Integer) {
 requires 0 <= n;
 requires 0 <= m;
 ensures truncating_remainder(n + m, 65521) == truncating_remainder(truncating_remainder(n, 65521) + truncating_remainder(m, 65521), 65521) by {
  apply(integer::truncation_identity(n, 65521));
  apply(integer::truncation_identity(m, 65521));
  apply(integer::nonnegative_dividend_remainder(n, 65521));
  apply(integer::nonnegative_dividend_remainder(m, 65521));
  have 0 <= n + m by { deduce(0 <= n, 0 <= m); }
  have 0 <= truncating_remainder(n, 65521) + truncating_remainder(m, 65521) by { deduce(0 <= truncating_remainder(n, 65521), 0 <= truncating_remainder(m, 65521)); }
  apply(integer::truncation_identity(truncating_remainder(n, 65521) + truncating_remainder(m, 65521), 65521));
  apply(integer::nonnegative_dividend_remainder(truncating_remainder(n, 65521) + truncating_remainder(m, 65521), 65521));
  apply(integer::positive_divisor_remainder_upper(truncating_remainder(n, 65521) + truncating_remainder(m, 65521), 65521));
  have truncating_remainder(truncating_remainder(n, 65521) + truncating_remainder(m, 65521), 65521) <= 65520 by { deduce(truncating_remainder(truncating_remainder(n, 65521) + truncating_remainder(m, 65521), 65521) <= 65521 - 1); }
  have n + m == (truncating_quotient(n, 65521) + truncating_quotient(m, 65521) + truncating_quotient(truncating_remainder(n, 65521) + truncating_remainder(m, 65521), 65521)) * 65521 + truncating_remainder(truncating_remainder(n, 65521) + truncating_remainder(m, 65521), 65521) by {
   deduce(n == truncating_quotient(n, 65521) * 65521 + truncating_remainder(n, 65521), m == truncating_quotient(m, 65521) * 65521 + truncating_remainder(m, 65521), truncating_remainder(n, 65521) + truncating_remainder(m, 65521) == truncating_quotient(truncating_remainder(n, 65521) + truncating_remainder(m, 65521), 65521) * 65521 + truncating_remainder(truncating_remainder(n, 65521) + truncating_remainder(m, 65521), 65521));
  }
  apply(adler_residue_unique(n + m, truncating_quotient(n, 65521) + truncating_quotient(m, 65521) + truncating_quotient(truncating_remainder(n, 65521) + truncating_remainder(m, 65521), 65521), truncating_remainder(truncating_remainder(n, 65521) + truncating_remainder(m, 65521), 65521)));
  close();
 }
}

function adler_spec_checksum(bytes: uint8[], length: int32, a0: Integer, b0: Integer) -> Integer {
 65536 * adler_spec_b(bytes, length, a0, b0) + adler_spec_a(bytes, length, a0)
}

theorem adler_spec_a_canonical(bytes: uint8[], n: int32, a0: Integer) {
 requires 0 <= n;
 requires 0 <= a0;
 ensures 0 <= adler_spec_a(bytes, n, a0) and adler_spec_a(bytes, n, a0) <= 65520 by {
  apply(adler_sum_nonnegative(bytes, n));
  have 0 <= a0 + adler_byte_sum(bytes, n) by { deduce(0 <= a0, 0 <= adler_byte_sum(bytes, n)); }
  apply(integer::nonnegative_dividend_remainder(a0 + adler_byte_sum(bytes, n), 65521));
  apply(integer::positive_divisor_remainder_upper(a0 + adler_byte_sum(bytes, n), 65521));
  have truncating_remainder(a0 + adler_byte_sum(bytes, n), 65521) <= 65520 by { deduce(truncating_remainder(a0 + adler_byte_sum(bytes, n), 65521) <= 65521 - 1); }
  reveal(adler_spec_a(bytes, n, a0));
  rewrite(adler_spec_a(bytes, n, a0), (truncating_remainder((to_integer(a0) + adler_byte_sum(bytes, n)), 65521) : Integer));
  all { 0 <= (truncating_remainder((to_integer(a0) + adler_byte_sum(bytes, n)), 65521) : Integer) => { close(); } (truncating_remainder((to_integer(a0) + adler_byte_sum(bytes, n)), 65521) : Integer) <= 65520 => { close(); } }
 }
}

theorem adler_spec_b_canonical(bytes: uint8[], n: int32, a0: Integer, b0: Integer) {
 requires 0 <= n;
 requires 0 <= a0;
 requires a0 <= 65520;
 requires 0 <= b0;
 ensures 0 <= adler_spec_b(bytes, n, a0, b0) and adler_spec_b(bytes, n, a0, b0) <= 65520 by {
  apply(adler_weighted_nonnegative(bytes, n));
  have 0 <= to_integer(n) by close();
  apply(integer::multiply_order_nonnegative(0, to_integer(n), a0));
  have 0 <= to_integer(n) * a0 by close();
  have 0 <= b0 + to_integer(n) * a0 by { deduce(0 <= b0, 0 <= to_integer(n) * a0); }
  have 0 <= b0 + to_integer(n) * a0 + adler_weighted_sum(bytes, n, n) by { deduce(0 <= b0 + to_integer(n) * a0, 0 <= adler_weighted_sum(bytes, n, n)); }
  apply(integer::nonnegative_dividend_remainder(b0 + to_integer(n) * a0 + adler_weighted_sum(bytes, n, n), 65521));
  apply(integer::positive_divisor_remainder_upper(b0 + to_integer(n) * a0 + adler_weighted_sum(bytes, n, n), 65521));
  have truncating_remainder(b0 + to_integer(n) * a0 + adler_weighted_sum(bytes, n, n), 65521) <= 65520 by { deduce(truncating_remainder(b0 + to_integer(n) * a0 + adler_weighted_sum(bytes, n, n), 65521) <= 65521 - 1); }
  reveal(adler_spec_b(bytes, n, a0, b0));
  rewrite(adler_spec_b(bytes, n, a0, b0), (truncating_remainder((to_integer(b0) + (to_integer(n) * to_integer(a0)) + adler_weighted_sum(bytes, n, n)), 65521) : Integer));
  all { 0 <= (truncating_remainder((to_integer(b0) + (to_integer(n) * to_integer(a0)) + adler_weighted_sum(bytes, n, n)), 65521) : Integer) => { close(); } (truncating_remainder((to_integer(b0) + (to_integer(n) * to_integer(a0)) + adler_weighted_sum(bytes, n, n)), 65521) : Integer) <= 65520 => { close(); } }
 }
}

theorem adler_spec_packing_bounds(bytes: uint8[], n: int32, a0: Integer, b0: Integer) {
 requires 0 <= n;
 requires 0 <= a0;
 requires a0 <= 65520;
 requires 0 <= b0;
 ensures 0 <= adler_spec_checksum(bytes, n, a0, b0) and adler_spec_checksum(bytes, n, a0, b0) <= 4293984240 by {
  apply(adler_spec_a_canonical(bytes, n, a0));
  apply(adler_spec_b_canonical(bytes, n, a0, b0));
  reveal(adler_spec_checksum(bytes, n, a0, b0));
  rewrite(adler_spec_checksum(bytes, n, a0, b0), (((65536 * adler_spec_b(bytes, n, a0, b0)) + adler_spec_a(bytes, n, a0)) : Integer));
  all {
      0 <= (((65536 * adler_spec_b(bytes, n, a0, b0)) + adler_spec_a(bytes, n, a0)) : Integer) => {
          deduce(0 <= adler_spec_b(bytes, n, a0, b0), 0 <= adler_spec_a(bytes, n, a0));
      }
      (((65536 * adler_spec_b(bytes, n, a0, b0)) + adler_spec_a(bytes, n, a0)) : Integer) <= 4293984240 => {
          deduce(adler_spec_b(bytes, n, a0, b0) <= 65520, adler_spec_a(bytes, n, a0) <= 65520);
      }
  }
 }
}

theorem adler_spec_empty(bytes: uint8[], a0: Integer, b0: Integer) {
 requires 0 <= a0;
 requires a0 <= 65520;
 requires 0 <= b0;
 requires b0 <= 65520;
 ensures adler_spec_a(bytes, 0, a0) == a0 by {
  apply(adler_sum_empty(bytes, 0));
  have a0 == 0 * 65521 + a0 by { deduce(); }
  apply(adler_residue_unique(a0, 0, a0));
  reveal(adler_spec_a(bytes, 0, a0));
  rewrite(adler_spec_a(bytes, 0, a0), (truncating_remainder((to_integer(a0) + adler_byte_sum(bytes, 0)), 65521) : Integer));
  rewrite(adler_byte_sum(bytes, 0), 0);
  deduce(truncating_remainder(a0, 65521) == a0);
 }
 ensures adler_spec_b(bytes, 0, a0, b0) == b0 by {
  apply(adler_sum_empty(bytes, 0));
  have b0 == 0 * 65521 + b0 by { deduce(); }
  apply(adler_residue_unique(b0, 0, b0));
  reveal(adler_spec_b(bytes, 0, a0, b0));
  rewrite(adler_spec_b(bytes, 0, a0, b0), (truncating_remainder((to_integer(b0) + (to_integer(0) * to_integer(a0)) + adler_weighted_sum(bytes, 0, 0)), 65521) : Integer));
  rewrite(adler_weighted_sum(bytes, 0, 0), 0);
  have b0 + 0 * a0 + 0 == b0 by { close(); }
  rewrite(b0 + 0 * a0 + 0, b0);
  close();
 }
}

theorem adler_byte_observation_same_index(bytes: uint8[], i: int32, j: int32) {
 requires i == j;
 ensures to_integer(bytes[i] as int32) == to_integer(bytes[j] as int32) by { rewrite(i, j); close(); }
}

theorem adler_sum_append_four(bytes: uint8[], n: int32) {
 requires 0 <= n;
 requires n <= 2147483643;
 ensures adler_byte_sum(bytes, n + 4) == adler_byte_sum(bytes, n) + to_integer(bytes[n] as int32) + to_integer(bytes[n + 1] as int32) + to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32) by {
  have 0 < to_integer(n + 1) by { deduce(0 <= n, n <= 2147483643); }
  have to_integer((n + 1) - 1) == to_integer(n) by { deduce(0 <= n, n <= 2147483643); }
  have defined(n + 1) by { deduce(0 <= n, n <= 2147483643); }
  apply(adler_sum_append(bytes, n + 1));
  have to_integer(n) == to_integer((n + 1) - 1) by deduce(to_integer((n + 1) - 1) == to_integer(n));
  have adler_byte_sum(bytes, n + 1) == adler_byte_sum(bytes, n) + to_integer(bytes[n] as int32) by {
   rewrite(to_integer(n), to_integer((n + 1) - 1));
   close();
  }
  have 0 < to_integer(n + 2) by { deduce(0 <= n, n <= 2147483643); }
  have to_integer((n + 2) - 1) == to_integer(n + 1) by { deduce(0 <= n, n <= 2147483643); }
  have defined(n + 2) by { deduce(0 <= n, n <= 2147483643); }
  apply(adler_sum_append(bytes, n + 2));
  have to_integer(n + 1) == to_integer((n + 2) - 1) by { deduce(to_integer((n + 2) - 1) == to_integer(n + 1)); }
  have adler_byte_sum(bytes, n + 2) == adler_byte_sum(bytes, n + 1) + to_integer(bytes[n + 1] as int32) by { rewrite(to_integer(n + 1), to_integer((n + 2) - 1)); close(); }
  have 0 < to_integer(n + 3) by { deduce(0 <= n, n <= 2147483643); }
  have to_integer((n + 3) - 1) == to_integer(n + 2) by { deduce(0 <= n, n <= 2147483643); }
  have defined(n + 3) by { deduce(0 <= n, n <= 2147483643); }
  apply(adler_sum_append(bytes, n + 3));
  have to_integer(n + 2) == to_integer((n + 3) - 1) by { deduce(to_integer((n + 3) - 1) == to_integer(n + 2)); }
  have adler_byte_sum(bytes, n + 3) == adler_byte_sum(bytes, n + 2) + to_integer(bytes[n + 2] as int32) by { rewrite(to_integer(n + 2), to_integer((n + 3) - 1)); close(); }
  have 0 < to_integer(n + 4) by { deduce(0 <= n, n <= 2147483643); }
  have to_integer((n + 4) - 1) == to_integer(n + 3) by { deduce(0 <= n, n <= 2147483643); }
  have defined(n + 4) by { deduce(0 <= n, n <= 2147483643); }
  apply(adler_sum_append(bytes, n + 4));
  have to_integer(n + 3) == to_integer((n + 4) - 1) by { deduce(to_integer((n + 4) - 1) == to_integer(n + 3)); }
  have adler_byte_sum(bytes, n + 4) == adler_byte_sum(bytes, n + 3) + to_integer(bytes[n + 3] as int32) by { rewrite(to_integer(n + 3), to_integer((n + 4) - 1)); close(); }
  rewrite(adler_byte_sum(bytes, n + 4), adler_byte_sum(bytes, n + 3) + to_integer(bytes[n + 3] as int32));
  rewrite(adler_byte_sum(bytes, n + 3), adler_byte_sum(bytes, n + 2) + to_integer(bytes[n + 2] as int32));
  rewrite(adler_byte_sum(bytes, n + 2), adler_byte_sum(bytes, n + 1) + to_integer(bytes[n + 1] as int32));
  rewrite(adler_byte_sum(bytes, n + 1), adler_byte_sum(bytes, n) + to_integer(bytes[n] as int32));
  deduce();
 }
}

theorem adler_weighted_append_four(bytes: uint8[], n: int32) {
 requires 0 <= n;
 requires n <= 2147483643;
 ensures adler_weighted_sum(bytes, n + 4, n + 4) == adler_weighted_sum(bytes, n, n) + 4 * adler_byte_sum(bytes, n) + 4 * to_integer(bytes[n] as int32) + 3 * to_integer(bytes[n + 1] as int32) + 2 * to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32) by {
  have 0 < to_integer(n + 1) by { deduce(0 <= n, n <= 2147483643); }
  have to_integer((n + 1) - 1) == to_integer(n) by { deduce(0 <= n, n <= 2147483643); }
  have defined(n + 1) by { deduce(0 <= n, n <= 2147483643); }
  apply(adler_sum_append(bytes, n + 1));
  have to_integer(n) == to_integer((n + 1) - 1) by deduce(to_integer((n + 1) - 1) == to_integer(n));
  have adler_byte_sum(bytes, n + 1) == adler_byte_sum(bytes, n) + to_integer(bytes[n] as int32) by {
   rewrite(to_integer(n), to_integer((n + 1) - 1));
   close();
  }
  have 0 < to_integer(n + 2) by { deduce(0 <= n, n <= 2147483643); }
  have to_integer((n + 2) - 1) == to_integer(n + 1) by { deduce(0 <= n, n <= 2147483643); }
  have defined(n + 2) by { deduce(0 <= n, n <= 2147483643); }
  apply(adler_sum_append(bytes, n + 2));
  have to_integer(n + 1) == to_integer((n + 2) - 1) by { deduce(to_integer((n + 2) - 1) == to_integer(n + 1)); }
  have adler_byte_sum(bytes, n + 2) == adler_byte_sum(bytes, n + 1) + to_integer(bytes[n + 1] as int32) by { rewrite(to_integer(n + 1), to_integer((n + 2) - 1)); close(); }
  have 0 < to_integer(n + 3) by { deduce(0 <= n, n <= 2147483643); }
  have to_integer((n + 3) - 1) == to_integer(n + 2) by { deduce(0 <= n, n <= 2147483643); }
  have defined(n + 3) by { deduce(0 <= n, n <= 2147483643); }
  apply(adler_sum_append(bytes, n + 3));
  have to_integer(n + 2) == to_integer((n + 3) - 1) by { deduce(to_integer((n + 3) - 1) == to_integer(n + 2)); }
  have adler_byte_sum(bytes, n + 3) == adler_byte_sum(bytes, n + 2) + to_integer(bytes[n + 2] as int32) by { rewrite(to_integer(n + 2), to_integer((n + 3) - 1)); close(); }
  have 0 < to_integer(n + 4) by { deduce(0 <= n, n <= 2147483643); }
  have to_integer((n + 4) - 1) == to_integer(n + 3) by { deduce(0 <= n, n <= 2147483643); }
  have defined(n + 4) by { deduce(0 <= n, n <= 2147483643); }
  apply(adler_sum_append(bytes, n + 4));
  have to_integer(n + 3) == to_integer((n + 4) - 1) by { deduce(to_integer((n + 4) - 1) == to_integer(n + 3)); }
  have adler_byte_sum(bytes, n + 4) == adler_byte_sum(bytes, n + 3) + to_integer(bytes[n + 3] as int32) by { rewrite(to_integer(n + 3), to_integer((n + 4) - 1)); close(); }
  apply(adler_weighted_prefix_step(bytes, n + 1));
  have adler_weighted_sum(bytes, n + 1, n + 1) == adler_weighted_sum(bytes, n, n) + adler_byte_sum(bytes, n + 1) by { deduce(adler_weighted_sum(bytes, n + 1, n + 1) == adler_weighted_sum(bytes, (n + 1) - 1, (n + 1) - 1) + adler_byte_sum(bytes, n + 1), to_integer((n + 1) - 1) == to_integer(n)); }
  apply(adler_weighted_prefix_step(bytes, n + 2));
  have adler_weighted_sum(bytes, n + 2, n + 2) == adler_weighted_sum(bytes, n + 1, n + 1) + adler_byte_sum(bytes, n + 2) by { rewrite(to_integer(n + 1), to_integer((n + 2) - 1)); close(); }
  apply(adler_weighted_prefix_step(bytes, n + 3));
  have adler_weighted_sum(bytes, n + 3, n + 3) == adler_weighted_sum(bytes, n + 2, n + 2) + adler_byte_sum(bytes, n + 3) by { rewrite(to_integer(n + 2), to_integer((n + 3) - 1)); close(); }
  apply(adler_weighted_prefix_step(bytes, n + 4));
  have adler_weighted_sum(bytes, n + 4, n + 4) == adler_weighted_sum(bytes, n + 3, n + 3) + adler_byte_sum(bytes, n + 4) by { rewrite(to_integer(n + 3), to_integer((n + 4) - 1)); close(); }
  rewrite(adler_weighted_sum(bytes, n + 4, n + 4), adler_weighted_sum(bytes, n + 3, n + 3) + adler_byte_sum(bytes, n + 4));
  rewrite(adler_weighted_sum(bytes, n + 3, n + 3), adler_weighted_sum(bytes, n + 2, n + 2) + adler_byte_sum(bytes, n + 3));
  rewrite(adler_weighted_sum(bytes, n + 2, n + 2), adler_weighted_sum(bytes, n + 1, n + 1) + adler_byte_sum(bytes, n + 2));
  rewrite(adler_weighted_sum(bytes, n + 1, n + 1), adler_weighted_sum(bytes, n, n) + adler_byte_sum(bytes, n + 1));
  rewrite(adler_byte_sum(bytes, n + 4), adler_byte_sum(bytes, n + 3) + to_integer(bytes[n + 3] as int32));
  rewrite(adler_byte_sum(bytes, n + 3), adler_byte_sum(bytes, n + 2) + to_integer(bytes[n + 2] as int32));
  rewrite(adler_byte_sum(bytes, n + 2), adler_byte_sum(bytes, n + 1) + to_integer(bytes[n + 1] as int32));
  rewrite(adler_byte_sum(bytes, n + 1), adler_byte_sum(bytes, n) + to_integer(bytes[n] as int32));
  deduce();
 }
}

// A signed quotient difference can witness congruence even when either
// representative is smaller. Both dividend interpretations remain nonnegative.
theorem adler_residue_congruent(n: Integer, m: Integer, q: Integer) {
 requires 0 <= n;
 requires 0 <= m;
 requires n == m + 65521 * q;
 ensures truncating_remainder(n, 65521) == truncating_remainder(m, 65521) by {
  apply(integer::truncation_identity(m, 65521));
  apply(integer::nonnegative_dividend_remainder(m, 65521));
  apply(integer::positive_divisor_remainder_upper(m, 65521));
  have truncating_remainder(m, 65521) <= 65520 by { deduce(truncating_remainder(m, 65521) <= 65521 - 1); }
  have n == (truncating_quotient(m, 65521) + q) * 65521 + truncating_remainder(m, 65521) by {
   deduce(n == m + 65521 * q, m == truncating_quotient(m, 65521) * 65521 + truncating_remainder(m, 65521));
  }
  apply(adler_residue_unique(n, truncating_quotient(m, 65521) + q, truncating_remainder(m, 65521)));
  close();
 }
}

theorem adler_spec_one(bytes: uint8[]) {
 ensures adler_spec_a(bytes, 1, 1) == truncating_remainder(1 + to_integer(bytes[0] as int32), 65521) by {
  apply(adler_sum_empty(bytes, 1));
  apply(adler_sum_append(bytes, 1));
  reveal(adler_spec_a(bytes, 1, 1));
  rewrite(adler_spec_a(bytes, 1, 1), (truncating_remainder((to_integer(1) + adler_byte_sum(bytes, 1)), 65521) : Integer));
  rewrite(adler_byte_sum(bytes, 1), adler_byte_sum(bytes, 0) + to_integer(bytes[0] as int32));
  rewrite(adler_byte_sum(bytes, 0), 0);
  close();
 }
 ensures adler_spec_b(bytes, 1, 1, 0) == truncating_remainder(1 + to_integer(bytes[0] as int32), 65521) by {
  apply(adler_sum_empty(bytes, 1));
  apply(adler_weighted_append(bytes, 1, 1));
  reveal(adler_spec_b(bytes, 1, 1, 0));
  rewrite(adler_spec_b(bytes, 1, 1, 0), (truncating_remainder((to_integer(0) + (to_integer(1) * to_integer(1)) + adler_weighted_sum(bytes, 1, 1)), 65521) : Integer));
  have adler_weighted_sum(bytes, 1, 1) == adler_weighted_sum(bytes, 0, 1) + to_integer(bytes[0] as int32) by { deduce(adler_weighted_sum(bytes, 1, 1) == adler_weighted_sum(bytes, 0, 1) + (1 - 0) * to_integer(bytes[0] as int32)); }
  rewrite(adler_weighted_sum(bytes, 1, 1), adler_weighted_sum(bytes, 0, 1) + to_integer(bytes[0] as int32));
  rewrite(adler_weighted_sum(bytes, 0, 1), 0);
  close();
 }
}

theorem adler_byte_offset_association(bytes: uint8[], prefix: int32, suffix: int32) {
 requires defined(prefix + suffix);
 ensures to_integer((bytes + prefix)[suffix] as int32) == to_integer(bytes[prefix + suffix] as int32) by {
  have (bytes + prefix) + suffix == bytes + (prefix + suffix) by { deduce(defined(prefix + suffix)); }
  have (bytes + prefix)[suffix] as int32 == bytes[prefix + suffix] as int32 by {
   rewrite((bytes + prefix) + suffix, bytes + (prefix + suffix)); close();
  }
  rewrite((bytes + prefix)[suffix] as int32, bytes[prefix + suffix] as int32); close();
 }
}

theorem adler_sum_concat(bytes: uint8[], prefix: int32, suffix: int32) {
 requires 0 <= prefix;
 requires 0 <= suffix;
 requires to_integer(prefix) <= to_integer(2147483647 - suffix);
 requires defined(prefix + suffix);
 ensures adler_byte_sum(bytes, prefix + suffix) == adler_byte_sum(bytes, prefix) + adler_byte_sum(bytes + prefix, suffix) by {
  let ih = induct(suffix);
  if suffix <= 0 {
   have suffix == 0 by { deduce(0 <= suffix, suffix <= 0); }
   have to_integer(prefix + suffix) == to_integer(prefix) by {
    apply(integer::int32_add_to_integer(prefix, suffix));
    rewrite(to_integer(prefix + suffix), to_integer(prefix) + to_integer(suffix));
    rewrite(suffix, 0);
    close();
   }
   apply(adler_sum_empty(bytes + prefix, 0));
   have adler_byte_sum(bytes + prefix, suffix) == 0 by { rewrite(suffix, 0); close(); }
   rewrite(to_integer(prefix + suffix), to_integer(prefix));
   deduce(adler_byte_sum(bytes + prefix, suffix) == 0);
  } else {
   have 0 < suffix by { close(); }
   have 0 <= to_integer(suffix - 1) by { deduce(0 < suffix); }
   have to_integer(suffix - 1) < to_integer(suffix) by { deduce(0 < suffix); }
   have 1 <= suffix by { deduce(0 < suffix); }
   have defined(suffix - 1);
   have defined(suffix - 1) by { close(); }
   have suffix <= 2147483647 by { close(); }
   have to_integer(suffix - 1) <= 2147483647 by { close(); }
   have defined(2147483647 - suffix);
   have defined(2147483647 - (suffix - 1));
   have defined(2147483647 - suffix) by { close(); }
   have defined(2147483647 - (suffix - 1)) by { close(); }
   have to_integer(2147483647 - suffix) == to_integer(2147483647) - to_integer(suffix);
   have to_integer(2147483647 - (suffix - 1)) == to_integer(2147483647) - to_integer(suffix - 1);
   have to_integer(suffix - 1) == to_integer(suffix) - to_integer(1);
   have to_integer(prefix) <= to_integer(2147483647 - (suffix - 1)) by { deduce(
    to_integer(prefix) <= to_integer(2147483647 - suffix),
    to_integer(2147483647 - suffix) == to_integer(2147483647) - to_integer(suffix),
    to_integer(2147483647 - (suffix - 1)) == to_integer(2147483647) - to_integer(suffix - 1),
    to_integer(suffix - 1) == to_integer(suffix) - to_integer(1)
   ); }
   have to_integer(prefix) <= to_integer(2147483647 - (suffix - 1)) by { close(); }
   have defined(prefix + (suffix - 1));
   have defined(prefix + (suffix - 1)) by { close(); }
   apply(ih(suffix - 1));
   have 0 < to_integer(prefix + suffix) by { deduce(0 <= prefix, 0 <= suffix, 0 < suffix, to_integer(prefix) <= to_integer(2147483647 - suffix), suffix <= 2147483647, defined(prefix + suffix), defined(suffix - 1), 0 <= to_integer(suffix - 1), defined(2147483647 - suffix), defined(2147483647 - (suffix - 1))); }
   have 1 <= to_integer(prefix + suffix) by { deduce(0 <= prefix, 0 <= suffix, 0 < suffix, to_integer(prefix) <= to_integer(2147483647 - suffix), suffix <= 2147483647, defined(prefix + suffix), defined(2147483647 - suffix)); }
   have defined((prefix + suffix) - 1);
   have defined((prefix + suffix) - 1) by { close(); }
   have to_integer(prefix + suffix) == to_integer(prefix) + to_integer(suffix);
   have to_integer(prefix + (suffix - 1)) == to_integer(prefix) + to_integer(suffix - 1);
   have to_integer((prefix + suffix) - 1) == to_integer(prefix + suffix) - to_integer(1);
   have to_integer((prefix + suffix) - 1) == to_integer(prefix + (suffix - 1)) by { deduce(
    to_integer(prefix + suffix) == to_integer(prefix) + to_integer(suffix),
    to_integer(prefix + (suffix - 1)) == to_integer(prefix) + to_integer(suffix - 1),
    to_integer((prefix + suffix) - 1) == to_integer(prefix + suffix) - to_integer(1),
    to_integer(suffix - 1) == to_integer(suffix) - to_integer(1)
   ); }
   have to_integer((prefix + suffix) - 1) == to_integer(prefix + (suffix - 1)) by { close(); }
   apply(adler_sum_append(bytes, prefix + suffix));
   apply(adler_sum_append(bytes + prefix, suffix));
   apply(adler_byte_offset_association(bytes, prefix, suffix - 1));
   have adler_byte_sum(bytes, (prefix + suffix) - 1) == adler_byte_sum(bytes, prefix) + adler_byte_sum(bytes + prefix, suffix - 1) by {
    rewrite(to_integer((prefix + suffix) - 1), to_integer(prefix + (suffix - 1))); close();
   }
   have to_integer(bytes[(prefix + suffix) - 1] as int32) == to_integer((bytes + prefix)[suffix - 1] as int32) by {
    rewrite(to_integer((prefix + suffix) - 1), to_integer(prefix + (suffix - 1))); rewrite(to_integer((bytes + prefix)[suffix - 1] as int32), to_integer(bytes[prefix + (suffix - 1)] as int32)); close();
   }
   rewrite(adler_byte_sum(bytes, prefix + suffix), adler_byte_sum(bytes, (prefix + suffix) - 1) + to_integer(bytes[(prefix + suffix) - 1] as int32));
   rewrite(adler_byte_sum(bytes + prefix, suffix), adler_byte_sum(bytes + prefix, suffix - 1) + to_integer((bytes + prefix)[suffix - 1] as int32));
   rewrite(adler_byte_sum(bytes, (prefix + suffix) - 1), adler_byte_sum(bytes, prefix) + adler_byte_sum(bytes + prefix, suffix - 1));
   rewrite(to_integer(bytes[(prefix + suffix) - 1] as int32), to_integer((bytes + prefix)[suffix - 1] as int32));
   close();
  }
 }
}

theorem adler_weighted_concat(bytes: uint8[], prefix: int32, suffix: int32, weight_end: int32) {
 requires 0 <= prefix;
 requires 0 <= suffix;
 requires to_integer(prefix) <= to_integer(2147483647 - suffix);
 requires defined(prefix + suffix);
 requires defined(weight_end - prefix);
 ensures adler_weighted_sum(bytes, prefix + suffix, weight_end) == adler_weighted_sum(bytes, prefix, weight_end) + adler_weighted_sum(bytes + prefix, suffix, weight_end - prefix) by {
  let ih = induct(suffix);
  have to_integer(weight_end - prefix) == to_integer(weight_end) - to_integer(prefix);
  if suffix <= 0 {
   have suffix == 0 by { deduce(0 <= suffix, suffix <= 0); }
   have to_integer(prefix + suffix) == to_integer(prefix) by {
    apply(integer::int32_add_to_integer(prefix, suffix));
    rewrite(to_integer(prefix + suffix), to_integer(prefix) + to_integer(suffix));
    rewrite(suffix, 0);
    close();
   }
   apply(adler_sum_empty(bytes + prefix, weight_end - prefix));
   have adler_weighted_sum(bytes + prefix, suffix, weight_end - prefix) == 0 by { rewrite(suffix, 0); close(); }
   rewrite(to_integer(prefix + suffix), to_integer(prefix));
   deduce(adler_weighted_sum(bytes + prefix, suffix, weight_end - prefix) == 0);
  } else {
   have 0 < suffix by { close(); }
   have 0 <= to_integer(suffix - 1) by { deduce(0 < suffix); }
   have to_integer(suffix - 1) < to_integer(suffix) by { deduce(0 < suffix); }
   have 1 <= suffix by { deduce(0 < suffix); }
   have defined(suffix - 1);
   have defined(suffix - 1) by { close(); }
   have suffix <= 2147483647 by { close(); }
   have to_integer(suffix - 1) <= 2147483647 by { close(); }
   have defined(2147483647 - suffix);
   have defined(2147483647 - (suffix - 1));
   have defined(2147483647 - suffix) by { close(); }
   have defined(2147483647 - (suffix - 1)) by { close(); }
   have to_integer(2147483647 - suffix) == to_integer(2147483647) - to_integer(suffix);
   have to_integer(2147483647 - (suffix - 1)) == to_integer(2147483647) - to_integer(suffix - 1);
   have to_integer(suffix - 1) == to_integer(suffix) - to_integer(1);
   have to_integer(prefix) <= to_integer(2147483647 - (suffix - 1)) by { deduce(
    to_integer(prefix) <= to_integer(2147483647 - suffix),
    to_integer(2147483647 - suffix) == to_integer(2147483647) - to_integer(suffix),
    to_integer(2147483647 - (suffix - 1)) == to_integer(2147483647) - to_integer(suffix - 1),
    to_integer(suffix - 1) == to_integer(suffix) - to_integer(1)
   ); }
   have to_integer(prefix) <= to_integer(2147483647 - (suffix - 1)) by { close(); }
   have defined(prefix + (suffix - 1));
   have defined(prefix + (suffix - 1)) by { close(); }
   apply(ih(suffix - 1));
   have 0 < to_integer(prefix + suffix) by { deduce(0 <= prefix, 0 <= suffix, 0 < suffix, to_integer(prefix) <= to_integer(2147483647 - suffix), suffix <= 2147483647, defined(prefix + suffix), defined(suffix - 1), 0 <= to_integer(suffix - 1), defined(2147483647 - suffix), defined(2147483647 - (suffix - 1))); }
   have 1 <= to_integer(prefix + suffix) by { deduce(0 <= prefix, 0 <= suffix, 0 < suffix, to_integer(prefix) <= to_integer(2147483647 - suffix), suffix <= 2147483647, defined(prefix + suffix), defined(2147483647 - suffix)); }
   have defined((prefix + suffix) - 1);
   have defined((prefix + suffix) - 1) by { close(); }
   have to_integer(prefix + suffix) == to_integer(prefix) + to_integer(suffix);
   have to_integer(prefix + (suffix - 1)) == to_integer(prefix) + to_integer(suffix - 1);
   have to_integer((prefix + suffix) - 1) == to_integer(prefix + suffix) - to_integer(1);
   have to_integer((prefix + suffix) - 1) == to_integer(prefix + (suffix - 1)) by { deduce(
    to_integer(prefix + suffix) == to_integer(prefix) + to_integer(suffix),
    to_integer(prefix + (suffix - 1)) == to_integer(prefix) + to_integer(suffix - 1),
    to_integer((prefix + suffix) - 1) == to_integer(prefix + suffix) - to_integer(1),
    to_integer(suffix - 1) == to_integer(suffix) - to_integer(1)
   ); }
   have to_integer((prefix + suffix) - 1) == to_integer(prefix + (suffix - 1)) by { close(); }
   apply(adler_weighted_append(bytes, prefix + suffix, weight_end));
   apply(adler_weighted_append(bytes + prefix, suffix, weight_end - prefix));
   apply(adler_byte_offset_association(bytes, prefix, suffix - 1));
   have adler_weighted_sum(bytes, (prefix + suffix) - 1, weight_end) == adler_weighted_sum(bytes, prefix, weight_end) + adler_weighted_sum(bytes + prefix, suffix - 1, weight_end - prefix) by {
    rewrite(to_integer((prefix + suffix) - 1), to_integer(prefix + (suffix - 1))); close();
   }
   have to_integer(bytes[(prefix + suffix) - 1] as int32) == to_integer((bytes + prefix)[suffix - 1] as int32) by {
    rewrite(to_integer((prefix + suffix) - 1), to_integer(prefix + (suffix - 1))); rewrite(to_integer((bytes + prefix)[suffix - 1] as int32), to_integer(bytes[prefix + (suffix - 1)] as int32)); close();
   }
   have to_integer(weight_end) - to_integer((prefix + suffix) - 1) == to_integer(weight_end - prefix) - to_integer(suffix - 1) by { deduce(
    to_integer(weight_end - prefix) == to_integer(weight_end) - to_integer(prefix),
    to_integer(prefix + suffix) == to_integer(prefix) + to_integer(suffix),
    to_integer((prefix + suffix) - 1) == to_integer(prefix + suffix) - to_integer(1),
    to_integer(suffix - 1) == to_integer(suffix) - to_integer(1)
   ); }
   have (to_integer(weight_end) - to_integer((prefix + suffix) - 1)) * to_integer(bytes[(prefix + suffix) - 1] as int32) == (to_integer(weight_end - prefix) - to_integer(suffix - 1)) * to_integer((bytes + prefix)[suffix - 1] as int32) by {
    rewrite(to_integer(weight_end) - to_integer((prefix + suffix) - 1), to_integer(weight_end - prefix) - to_integer(suffix - 1));
    rewrite(to_integer(bytes[(prefix + suffix) - 1] as int32), to_integer((bytes + prefix)[suffix - 1] as int32));
    close();
   }
   deduce(
    adler_weighted_sum(bytes, prefix + suffix, weight_end) == adler_weighted_sum(bytes, (prefix + suffix) - 1, weight_end) + (to_integer(weight_end) - to_integer((prefix + suffix) - 1)) * to_integer(bytes[(prefix + suffix) - 1] as int32),
    adler_weighted_sum(bytes + prefix, suffix, weight_end - prefix) == adler_weighted_sum(bytes + prefix, suffix - 1, weight_end - prefix) + (to_integer(weight_end - prefix) - to_integer(suffix - 1)) * to_integer((bytes + prefix)[suffix - 1] as int32),
    adler_weighted_sum(bytes, (prefix + suffix) - 1, weight_end) == adler_weighted_sum(bytes, prefix, weight_end) + adler_weighted_sum(bytes + prefix, suffix - 1, weight_end - prefix),
    to_integer(bytes[(prefix + suffix) - 1] as int32) == to_integer((bytes + prefix)[suffix - 1] as int32),
    to_integer(weight_end) - to_integer((prefix + suffix) - 1) == to_integer(weight_end - prefix) - to_integer(suffix - 1),
    (to_integer(weight_end) - to_integer((prefix + suffix) - 1)) * to_integer(bytes[(prefix + suffix) - 1] as int32) == (to_integer(weight_end - prefix) - to_integer(suffix - 1)) * to_integer((bytes + prefix)[suffix - 1] as int32)
   );
  }
 }
}

theorem adler_residue_add_left(n: Integer, m: Integer) {
 requires 0 <= n;
 requires 0 <= m;
 ensures truncating_remainder(n + m, 65521) == truncating_remainder(truncating_remainder(n, 65521) + m, 65521) by {
  apply(integer::truncation_identity(n, 65521));
  apply(integer::nonnegative_dividend_remainder(n, 65521));
  have 0 <= n + m by { deduce(0 <= n, 0 <= m); }
  have 0 <= truncating_remainder(n, 65521) + m by { deduce(0 <= truncating_remainder(n, 65521), 0 <= m); }
  have n + m == (truncating_remainder(n, 65521) + m) + 65521 * truncating_quotient(n, 65521) by { deduce(n == truncating_quotient(n, 65521) * 65521 + truncating_remainder(n, 65521)); }
  apply(adler_residue_congruent(n + m, truncating_remainder(n, 65521) + m, truncating_quotient(n, 65521)));
  close();
 }
}

theorem adler_spec_a_concat(bytes: uint8[], prefix: int32, suffix: int32, a0: Integer) {
 requires 0 <= prefix;
 requires 0 <= suffix;
 requires to_integer(prefix) <= to_integer(2147483647 - suffix);
 requires defined(prefix + suffix);
 requires 0 <= a0;
 ensures adler_spec_a(bytes, prefix + suffix, a0) == adler_spec_a(bytes + prefix, suffix, adler_spec_a(bytes, prefix, a0)) by {
  apply(adler_sum_concat(bytes, prefix, suffix));
  apply(adler_sum_nonnegative(bytes, prefix));
  apply(adler_sum_nonnegative(bytes + prefix, suffix));
  have 0 <= a0 + adler_byte_sum(bytes, prefix) by { deduce(0 <= a0, 0 <= adler_byte_sum(bytes, prefix)); }
  apply(adler_residue_add_left(a0 + adler_byte_sum(bytes, prefix), adler_byte_sum(bytes + prefix, suffix)));
  reveal(adler_spec_a(bytes, prefix + suffix, a0));
  rewrite(adler_spec_a(bytes, prefix + suffix, a0), truncating_remainder(a0 + adler_byte_sum(bytes, prefix + suffix), 65521));
  reveal(adler_spec_a(bytes + prefix, suffix, adler_spec_a(bytes, prefix, a0)));
  rewrite(adler_spec_a(bytes + prefix, suffix, adler_spec_a(bytes, prefix, a0)), truncating_remainder(adler_spec_a(bytes, prefix, a0) + adler_byte_sum(bytes + prefix, suffix), 65521));
  reveal(adler_spec_a(bytes, prefix, a0));
  rewrite(adler_spec_a(bytes, prefix, a0), truncating_remainder(a0 + adler_byte_sum(bytes, prefix), 65521));
  rewrite(adler_byte_sum(bytes, prefix + suffix), adler_byte_sum(bytes, prefix) + adler_byte_sum(bytes + prefix, suffix));
  have a0 + (adler_byte_sum(bytes, prefix) + adler_byte_sum(bytes + prefix, suffix)) == (a0 + adler_byte_sum(bytes, prefix)) + adler_byte_sum(bytes + prefix, suffix) by { deduce(); }
  rewrite(a0 + (adler_byte_sum(bytes, prefix) + adler_byte_sum(bytes + prefix, suffix)), (a0 + adler_byte_sum(bytes, prefix)) + adler_byte_sum(bytes + prefix, suffix));
  close();
 }
}

theorem adler_sum_upper(bytes: uint8[], n: int32) {
 requires 0 <= n;
 ensures adler_byte_sum(bytes, n) <= 255 * to_integer(n) by {
  let ih = induct(n);
  if n <= 0 {
   have n == 0 by { deduce(0 <= n, n <= 0); }
   apply(adler_sum_empty(bytes, 0));
   rewrite(n, 0);
   deduce(adler_byte_sum(bytes, 0) == 0);
  } else {
   have 0 < n by { close(); }
   have 0 <= to_integer(n - 1) by { deduce(0 < n); }
   have to_integer(n - 1) < to_integer(n) by { deduce(0 < n); }
   have defined(n - 1) by { deduce(0 < n); }
   apply(ih(n - 1));
   apply(adler_sum_append(bytes, n));
   apply(adler_byte_bounds(bytes[n - 1]));
   have to_integer(n - 1) == to_integer(n) - to_integer(1);
   deduce(
    adler_byte_sum(bytes, n - 1) <= 255 * to_integer(n - 1),
    adler_byte_sum(bytes, n) == adler_byte_sum(bytes, n - 1) + to_integer(bytes[n - 1] as int32),
    to_integer(bytes[n - 1] as int32) <= 255,
    to_integer(n - 1) == to_integer(n) - to_integer(1)
   );
  }
 }
}

theorem adler_seed_polynomial(x: Integer, y: Integer, k: Integer, z: Integer, qa: Integer, ra: Integer, qb: Integer, rb: Integer) {
 requires x == qa * 65521 + ra;
 requires y == qb * 65521 + rb;
 ensures y + k * x + z == (rb + k * ra + z) + 65521 * (qb + k * qa) by {
  rewrite(y, qb * 65521 + rb);
  rewrite(x, qa * 65521 + ra);
  deduce();
 }
}

theorem adler_residue_seed_update(x: Integer, y: Integer, k: Integer, z: Integer) {
 requires 0 <= x;
 requires x <= 549755879424;
 requires 0 <= y;
 requires 0 <= k;
 requires k <= 2147483647;
 requires 0 <= z;
 ensures truncating_remainder(y + k * x + z, 65521) == truncating_remainder(truncating_remainder(y, 65521) + k * truncating_remainder(x, 65521) + z, 65521) by {
  apply(integer::truncation_identity(x, 65521));
  apply(integer::truncation_identity(y, 65521));
  apply(integer::nonnegative_dividend_remainder(x, 65521));
  apply(integer::nonnegative_dividend_remainder(y, 65521));
  apply(integer::positive_divisor_remainder_upper(x, 65521));
  have truncating_remainder(x, 65521) <= 65520 by { deduce(truncating_remainder(x, 65521) <= 65521 - 1); }
  have 0 <= k * x by { deduce(0 <= k, k <= 2147483647, 0 <= x, x <= 549755879424); }
  have 0 <= k * truncating_remainder(x, 65521) by { deduce(0 <= k, k <= 2147483647, 0 <= truncating_remainder(x, 65521), truncating_remainder(x, 65521) <= 65520); }
  have 0 <= y + k * x + z by { deduce(0 <= y, 0 <= k * x, 0 <= z); }
  have 0 <= truncating_remainder(y, 65521) + k * truncating_remainder(x, 65521) + z by { deduce(0 <= truncating_remainder(y, 65521), 0 <= k * truncating_remainder(x, 65521), 0 <= z); }
  apply(adler_seed_polynomial(x, y, k, z, truncating_quotient(x, 65521), truncating_remainder(x, 65521), truncating_quotient(y, 65521), truncating_remainder(y, 65521)));
  apply(adler_residue_congruent(y + k * x + z, truncating_remainder(y, 65521) + k * truncating_remainder(x, 65521) + z, truncating_quotient(y, 65521) + k * truncating_quotient(x, 65521)));
  close();
 }
}

// The definedness facts, stated apart so the observations of
// `adler_concat_index_partition` are stated where these are established.
theorem adler_concat_index_partition_defined(prefix: int32, suffix: int32) {
 requires 0 <= prefix;
 requires 0 <= suffix;
 requires to_integer(prefix) <= to_integer(2147483647 - suffix);
 requires defined(prefix + suffix);
 ensures defined((prefix + suffix) - prefix) by {
  have to_integer(prefix + suffix) == to_integer(prefix) + to_integer(suffix);
  have to_integer(prefix) <= to_integer(prefix + suffix) by { deduce(
   to_integer(prefix + suffix) == to_integer(prefix) + to_integer(suffix),
   to_integer(0) <= to_integer(suffix)
  ); }
  have to_integer(prefix) <= to_integer(prefix + suffix) by { close(); }
  have defined((prefix + suffix) - prefix);
  close();
 }
}

theorem adler_concat_index_partition(prefix: int32, suffix: int32) {
 requires 0 <= prefix;
 requires 0 <= suffix;
 requires to_integer(prefix) <= to_integer(2147483647 - suffix);
 requires defined(prefix + suffix);
 requires defined((prefix + suffix) - prefix);
 ensures defined((prefix + suffix) - prefix) by { close(); }
 ensures to_integer((prefix + suffix) - prefix) == to_integer(suffix) by {
  have to_integer(prefix + suffix) == to_integer(prefix) + to_integer(suffix);
  have to_integer((prefix + suffix) - prefix) == to_integer(prefix + suffix) - to_integer(prefix);
  deduce(
   to_integer((prefix + suffix) - prefix) == to_integer(prefix + suffix) - to_integer(prefix),
   to_integer(prefix + suffix) == to_integer(prefix) + to_integer(suffix)
  );
 }
}

theorem adler_weighted_prefix_concat(bytes: uint8[], prefix: int32, suffix: int32) {
 requires 0 <= prefix;
 requires 0 <= suffix;
 requires to_integer(prefix) <= to_integer(2147483647 - suffix);
 requires defined(prefix + suffix);
 ensures adler_weighted_sum(bytes, prefix + suffix, prefix + suffix) == adler_weighted_sum(bytes, prefix, prefix) + to_integer(suffix) * adler_byte_sum(bytes, prefix) + adler_weighted_sum(bytes + prefix, suffix, suffix) by {
  apply(adler_concat_index_partition_defined(prefix, suffix)); apply(adler_concat_index_partition(prefix, suffix));
  have defined((prefix + suffix) - prefix) by { close(); }
  have to_integer((prefix + suffix) - prefix) == to_integer(suffix) by { close(); }
  apply(adler_weighted_concat(bytes, prefix, suffix, prefix + suffix));
  have adler_weighted_sum(bytes, prefix + suffix, prefix + suffix) == adler_weighted_sum(bytes, prefix, prefix + suffix) + adler_weighted_sum(bytes + prefix, suffix, suffix) by {
   rewrite(to_integer(suffix), to_integer((prefix + suffix) - prefix));
   close();
  }
  apply(adler_weight_shift(bytes, prefix, prefix, prefix + suffix));
  have to_integer(prefix + suffix) == to_integer(prefix) + to_integer(suffix);
  have to_integer(prefix + suffix) - to_integer(prefix) == to_integer(suffix) by { deduce(
   to_integer(prefix + suffix) == to_integer(prefix) + to_integer(suffix)
  ); }
  have adler_weighted_sum(bytes, prefix, prefix + suffix) - adler_weighted_sum(bytes, prefix, prefix) == to_integer(suffix) * adler_byte_sum(bytes, prefix) by {
   rewrite(to_integer(suffix), to_integer(prefix + suffix) - to_integer(prefix));
   close();
  }
  deduce(
   adler_weighted_sum(bytes, prefix + suffix, prefix + suffix) == adler_weighted_sum(bytes, prefix, prefix + suffix) + adler_weighted_sum(bytes + prefix, suffix, suffix),
   adler_weighted_sum(bytes, prefix, prefix + suffix) - adler_weighted_sum(bytes, prefix, prefix) == to_integer(suffix) * adler_byte_sum(bytes, prefix)
  );
 }
}

theorem adler_join_seed_polynomial(a0: Integer, b0: Integer, p: Integer, s: Integer, sp: Integer, wp: Integer, wt: Integer) {
 ensures b0 + (p + s) * a0 + (wp + s * sp + wt) == (b0 + p * a0 + wp) + s * (a0 + sp) + wt by {
  deduce();
 }
}

theorem adler_spec_b_concat(bytes: uint8[], prefix: int32, suffix: int32, a0: Integer, b0: Integer) {
 requires 0 <= prefix;
 requires 0 <= suffix;
 requires to_integer(prefix) <= to_integer(2147483647 - suffix);
 requires defined(prefix + suffix);
 requires 0 <= a0;
 requires a0 <= 65520;
 requires 0 <= b0;
 ensures adler_spec_b(bytes, prefix + suffix, a0, b0) == adler_spec_b(bytes + prefix, suffix, adler_spec_a(bytes, prefix, a0), adler_spec_b(bytes, prefix, a0, b0)) by {
  apply(adler_weighted_prefix_concat(bytes, prefix, suffix));
  apply(adler_sum_nonnegative(bytes, prefix));
  apply(adler_sum_upper(bytes, prefix));
  apply(adler_weighted_nonnegative(bytes, prefix));
  apply(adler_weighted_nonnegative(bytes + prefix, suffix));
  have prefix <= 2147483647 by { close(); }
  have suffix <= 2147483647 by { close(); }
  have 0 <= to_integer(prefix) by { deduce(to_integer(0) <= to_integer(prefix)); }
  have to_integer(prefix) <= 2147483647 by { deduce(to_integer(prefix) <= to_integer(2147483647)); }
  apply(integer::multiply_order_nonnegative(0, to_integer(prefix), a0));
  have 0 <= to_integer(prefix) * a0 by close();
  have 0 <= a0 + adler_byte_sum(bytes, prefix) by { deduce(0 <= a0, 0 <= adler_byte_sum(bytes, prefix)); }
  have 255 * to_integer(prefix) <= 547608329985 by { deduce(to_integer(prefix) <= 2147483647); }
  have adler_byte_sum(bytes, prefix) <= 547608329985 by { deduce(
   adler_byte_sum(bytes, prefix) <= 255 * to_integer(prefix),
   255 * to_integer(prefix) <= 547608329985
  ); }
  have a0 + adler_byte_sum(bytes, prefix) <= 549755879424 by { deduce(
   a0 <= 65520, adler_byte_sum(bytes, prefix) <= 547608329985
  ); }
  have 0 <= b0 + to_integer(prefix) * a0 + adler_weighted_sum(bytes, prefix, prefix) by { deduce(0 <= b0, 0 <= to_integer(prefix) * a0, 0 <= adler_weighted_sum(bytes, prefix, prefix)); }
  have 0 <= to_integer(suffix) by { deduce(to_integer(0) <= to_integer(suffix)); }
  have to_integer(suffix) <= 2147483647 by { deduce(to_integer(suffix) <= to_integer(2147483647)); }
  apply(adler_residue_seed_update(a0 + adler_byte_sum(bytes, prefix), b0 + to_integer(prefix) * a0 + adler_weighted_sum(bytes, prefix, prefix), to_integer(suffix), adler_weighted_sum(bytes + prefix, suffix, suffix)));
  have to_integer(prefix + suffix) == to_integer(prefix) + to_integer(suffix);
  apply(adler_join_seed_polynomial(a0, b0, to_integer(prefix), to_integer(suffix), adler_byte_sum(bytes, prefix), adler_weighted_sum(bytes, prefix, prefix), adler_weighted_sum(bytes + prefix, suffix, suffix)));
  reveal(adler_spec_b(bytes, prefix + suffix, a0, b0));
  rewrite(adler_spec_b(bytes, prefix + suffix, a0, b0), truncating_remainder(b0 + to_integer(prefix + suffix) * a0 + adler_weighted_sum(bytes, prefix + suffix, prefix + suffix), 65521));
  have adler_spec_b(bytes + prefix, suffix, adler_spec_a(bytes, prefix, a0), adler_spec_b(bytes, prefix, a0, b0)) ==
    truncating_remainder(adler_spec_b(bytes, prefix, a0, b0) + to_integer(suffix) * adler_spec_a(bytes, prefix, a0) + adler_weighted_sum(bytes + prefix, suffix, suffix), 65521) by {
    reveal(adler_spec_b(bytes + prefix, suffix, adler_spec_a(bytes, prefix, a0), adler_spec_b(bytes, prefix, a0, b0)));
    close();
  }
  rewrite(adler_spec_b(bytes + prefix, suffix, adler_spec_a(bytes, prefix, a0), adler_spec_b(bytes, prefix, a0, b0)),
    truncating_remainder(adler_spec_b(bytes, prefix, a0, b0) + to_integer(suffix) * adler_spec_a(bytes, prefix, a0) + adler_weighted_sum(bytes + prefix, suffix, suffix), 65521));
  have adler_spec_a(bytes, prefix, a0) ==
    truncating_remainder(a0 + adler_byte_sum(bytes, prefix), 65521) by {
    reveal(adler_spec_a(bytes, prefix, a0));
    close();
  }
  have adler_spec_b(bytes, prefix, a0, b0) ==
    truncating_remainder(b0 + to_integer(prefix) * a0 + adler_weighted_sum(bytes, prefix, prefix), 65521) by {
    reveal(adler_spec_b(bytes, prefix, a0, b0));
    close();
  }
  rewrite(adler_spec_a(bytes, prefix, a0), truncating_remainder(a0 + adler_byte_sum(bytes, prefix), 65521));
  rewrite(adler_spec_b(bytes, prefix, a0, b0), truncating_remainder(b0 + to_integer(prefix) * a0 + adler_weighted_sum(bytes, prefix, prefix), 65521));
  rewrite(adler_weighted_sum(bytes, prefix + suffix, prefix + suffix), adler_weighted_sum(bytes, prefix, prefix) + to_integer(suffix) * adler_byte_sum(bytes, prefix) + adler_weighted_sum(bytes + prefix, suffix, suffix));
  rewrite(to_integer(prefix + suffix), to_integer(prefix) + to_integer(suffix));
  rewrite(b0 + (to_integer(prefix) + to_integer(suffix)) * a0 + (adler_weighted_sum(bytes, prefix, prefix) + to_integer(suffix) * adler_byte_sum(bytes, prefix) + adler_weighted_sum(bytes + prefix, suffix, suffix)), (b0 + to_integer(prefix) * a0 + adler_weighted_sum(bytes, prefix, prefix)) + to_integer(suffix) * (a0 + adler_byte_sum(bytes, prefix)) + adler_weighted_sum(bytes + prefix, suffix, suffix));
  close();
 }
}

theorem adler_spec_checksum_concat(bytes: uint8[], prefix: int32, suffix: int32, a0: Integer, b0: Integer) {
 requires 0 <= prefix;
 requires 0 <= suffix;
 requires to_integer(prefix) <= to_integer(2147483647 - suffix);
 requires defined(prefix + suffix);
 requires 0 <= a0;
 requires a0 <= 65520;
 requires 0 <= b0;
 ensures adler_spec_checksum(bytes, prefix + suffix, a0, b0) == adler_spec_checksum(bytes + prefix, suffix, adler_spec_a(bytes, prefix, a0), adler_spec_b(bytes, prefix, a0, b0)) by {
  apply(adler_spec_a_concat(bytes, prefix, suffix, a0));
  apply(adler_spec_b_concat(bytes, prefix, suffix, a0, b0));
  reveal(adler_spec_checksum(bytes, prefix + suffix, a0, b0));
  rewrite(adler_spec_checksum(bytes, prefix + suffix, a0, b0), 65536 * adler_spec_b(bytes, prefix + suffix, a0, b0) + adler_spec_a(bytes, prefix + suffix, a0));
  reveal(adler_spec_checksum(bytes + prefix, suffix, adler_spec_a(bytes, prefix, a0), adler_spec_b(bytes, prefix, a0, b0)));
  rewrite(adler_spec_checksum(bytes + prefix, suffix, adler_spec_a(bytes, prefix, a0), adler_spec_b(bytes, prefix, a0, b0)), 65536 * adler_spec_b(bytes + prefix, suffix, adler_spec_a(bytes, prefix, a0), adler_spec_b(bytes, prefix, a0, b0)) + adler_spec_a(bytes + prefix, suffix, adler_spec_a(bytes, prefix, a0)));
  rewrite(adler_spec_a(bytes, prefix + suffix, a0), adler_spec_a(bytes + prefix, suffix, adler_spec_a(bytes, prefix, a0)));
  rewrite(adler_spec_b(bytes, prefix + suffix, a0, b0), adler_spec_b(bytes + prefix, suffix, adler_spec_a(bytes, prefix, a0), adler_spec_b(bytes, prefix, a0, b0)));
  close();
 }
}

theorem adler_spec_four(bytes: uint8[]) {
 ensures adler_spec_a(bytes, 4, 1) == truncating_remainder(1 + to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32) + to_integer(bytes[3] as int32), 65521) by {
  apply(adler_sum_empty(bytes, 0));
  apply(adler_sum_append_four(bytes, 0));
  have 1 + (0 + to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32) + to_integer(bytes[3] as int32)) == 1 + to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32) + to_integer(bytes[3] as int32) by { deduce(); }
  reveal(adler_spec_a(bytes, 4, 1));
  rewrite(adler_spec_a(bytes, 4, 1), truncating_remainder(1 + adler_byte_sum(bytes, 4), 65521));
  rewrite(adler_byte_sum(bytes, 4), adler_byte_sum(bytes, 0) + to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32) + to_integer(bytes[3] as int32));
  rewrite(adler_byte_sum(bytes, 0), 0);
  rewrite(1 + (0 + to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32) + to_integer(bytes[3] as int32)), 1 + to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32) + to_integer(bytes[3] as int32)); close();
 }
 ensures adler_spec_b(bytes, 4, 1, 0) == truncating_remainder(4 + 4 * to_integer(bytes[0] as int32) + 3 * to_integer(bytes[1] as int32) + 2 * to_integer(bytes[2] as int32) + to_integer(bytes[3] as int32), 65521) by {
  apply(adler_sum_empty(bytes, 0));
  apply(adler_weighted_append_four(bytes, 0));
  have 0 + 4 * 1 + (0 + 4 * 0 + 4 * to_integer(bytes[0] as int32) + 3 * to_integer(bytes[1] as int32) + 2 * to_integer(bytes[2] as int32) + to_integer(bytes[3] as int32)) == 4 + 4 * to_integer(bytes[0] as int32) + 3 * to_integer(bytes[1] as int32) + 2 * to_integer(bytes[2] as int32) + to_integer(bytes[3] as int32) by { deduce(); }
  reveal(adler_spec_b(bytes, 4, 1, 0));
  rewrite(adler_spec_b(bytes, 4, 1, 0), truncating_remainder(0 + to_integer(4) * 1 + adler_weighted_sum(bytes, 4, 4), 65521));
  rewrite(adler_weighted_sum(bytes, 4, 4), adler_weighted_sum(bytes, 0, 0) + 4 * adler_byte_sum(bytes, 0) + 4 * to_integer(bytes[0] as int32) + 3 * to_integer(bytes[1] as int32) + 2 * to_integer(bytes[2] as int32) + to_integer(bytes[3] as int32));
  rewrite(adler_weighted_sum(bytes, 0, 0), 0);
  rewrite(adler_byte_sum(bytes, 0), 0);
  rewrite(0 + 4 * 1 + (0 + 4 * 0 + 4 * to_integer(bytes[0] as int32) + 3 * to_integer(bytes[1] as int32) + 2 * to_integer(bytes[2] as int32) + to_integer(bytes[3] as int32)), 4 + 4 * to_integer(bytes[0] as int32) + 3 * to_integer(bytes[1] as int32) + 2 * to_integer(bytes[2] as int32) + to_integer(bytes[3] as int32)); close();
 }
}

theorem adler_spec_two(bytes: uint8[]) {
 ensures adler_spec_a(bytes, 2, 1) == truncating_remainder(1 + to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32), 65521) by {
  apply(adler_sum_empty(bytes, 2));
  apply(adler_sum_append(bytes, 1));
  apply(adler_sum_append(bytes, 2));
  have adler_byte_sum(bytes, 2) == to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32) by { deduce(adler_byte_sum(bytes, 0) == 0, adler_byte_sum(bytes, 1) == adler_byte_sum(bytes, 0) + to_integer(bytes[0] as int32), adler_byte_sum(bytes, 2) == adler_byte_sum(bytes, 1) + to_integer(bytes[1] as int32)); }
  have 1 + (to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32)) == 1 + to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32) by { deduce(); }
  reveal(adler_spec_a(bytes, 2, 1));
  rewrite(adler_spec_a(bytes, 2, 1), truncating_remainder(1 + adler_byte_sum(bytes, 2), 65521));
  rewrite(adler_byte_sum(bytes, 2), to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32));
  rewrite(1 + (to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32)), 1 + to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32));
  close();
 }
 ensures adler_spec_b(bytes, 2, 1, 0) == truncating_remainder(2 + 2 * to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32), 65521) by {
  apply(adler_sum_empty(bytes, 2));
  apply(adler_weighted_append(bytes, 1, 2));
  apply(adler_weighted_append(bytes, 2, 2));
  have adler_weighted_sum(bytes, 2, 2) == 2 * to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32) by { deduce(adler_weighted_sum(bytes, 0, 2) == 0, adler_weighted_sum(bytes, 1, 2) == adler_weighted_sum(bytes, 0, 2) + (2 - 0) * to_integer(bytes[0] as int32), adler_weighted_sum(bytes, 2, 2) == adler_weighted_sum(bytes, 1, 2) + (2 - 1) * to_integer(bytes[1] as int32)); }
  have 0 + 2 * 1 + (2 * to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32)) == 2 + 2 * to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32) by { deduce(); }
  reveal(adler_spec_b(bytes, 2, 1, 0));
  rewrite(adler_spec_b(bytes, 2, 1, 0), truncating_remainder(0 + to_integer(2) * 1 + adler_weighted_sum(bytes, 2, 2), 65521));
  rewrite(adler_weighted_sum(bytes, 2, 2), 2 * to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32));
  rewrite(0 + 2 * 1 + (2 * to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32)), 2 + 2 * to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32));
  close();
 }
}

theorem adler_spec_three(bytes: uint8[]) {
 ensures adler_spec_a(bytes, 3, 1) == truncating_remainder(1 + to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32), 65521) by {
  apply(adler_sum_empty(bytes, 3));
  apply(adler_sum_append(bytes, 1));
  apply(adler_sum_append(bytes, 2));
  apply(adler_sum_append(bytes, 3));
  have adler_byte_sum(bytes, 3) == to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32) by { deduce(adler_byte_sum(bytes, 0) == 0, adler_byte_sum(bytes, 1) == adler_byte_sum(bytes, 0) + to_integer(bytes[0] as int32), adler_byte_sum(bytes, 2) == adler_byte_sum(bytes, 1) + to_integer(bytes[1] as int32), adler_byte_sum(bytes, 3) == adler_byte_sum(bytes, 2) + to_integer(bytes[2] as int32)); }
  have 1 + (to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32)) == 1 + to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32) by { deduce(); }
  reveal(adler_spec_a(bytes, 3, 1));
  rewrite(adler_spec_a(bytes, 3, 1), truncating_remainder(1 + adler_byte_sum(bytes, 3), 65521));
  rewrite(adler_byte_sum(bytes, 3), to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32));
  rewrite(1 + (to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32)), 1 + to_integer(bytes[0] as int32) + to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32));
  close();
 }
 ensures adler_spec_b(bytes, 3, 1, 0) == truncating_remainder(3 + 3 * to_integer(bytes[0] as int32) + 2 * to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32), 65521) by {
  apply(adler_sum_empty(bytes, 3));
  apply(adler_weighted_append(bytes, 1, 3));
  apply(adler_weighted_append(bytes, 2, 3));
  apply(adler_weighted_append(bytes, 3, 3));
  have adler_weighted_sum(bytes, 3, 3) == 3 * to_integer(bytes[0] as int32) + 2 * to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32) by { deduce(adler_weighted_sum(bytes, 0, 3) == 0, adler_weighted_sum(bytes, 1, 3) == adler_weighted_sum(bytes, 0, 3) + (3 - 0) * to_integer(bytes[0] as int32), adler_weighted_sum(bytes, 2, 3) == adler_weighted_sum(bytes, 1, 3) + (3 - 1) * to_integer(bytes[1] as int32), adler_weighted_sum(bytes, 3, 3) == adler_weighted_sum(bytes, 2, 3) + (3 - 2) * to_integer(bytes[2] as int32)); }
  have 0 + 3 * 1 + (3 * to_integer(bytes[0] as int32) + 2 * to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32)) == 3 + 3 * to_integer(bytes[0] as int32) + 2 * to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32) by { deduce(); }
  reveal(adler_spec_b(bytes, 3, 1, 0));
  rewrite(adler_spec_b(bytes, 3, 1, 0), truncating_remainder(0 + to_integer(3) * 1 + adler_weighted_sum(bytes, 3, 3), 65521));
  rewrite(adler_weighted_sum(bytes, 3, 3), 3 * to_integer(bytes[0] as int32) + 2 * to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32));
  rewrite(0 + 3 * 1 + (3 * to_integer(bytes[0] as int32) + 2 * to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32)), 3 + 3 * to_integer(bytes[0] as int32) + 2 * to_integer(bytes[1] as int32) + to_integer(bytes[2] as int32));
  close();
 }
}

// Extensionality uses only equality of the selected input bytes; it grants no memory authority.
theorem adler_sums_extensional(left: uint8[], right: uint8[], bound: int32, n: int32, weight: int32) {
 requires 0 <= n;
 requires n <= bound;
 requires forall (k: int32) { 0 <= k and k < bound implies left[k] == right[k] };
 ensures adler_byte_sum(left, n) == adler_byte_sum(right, n) and adler_weighted_sum(left, n, weight) == adler_weighted_sum(right, n, weight) by {
  let ih = induct(n);
  if n <= 0 {
   apply(adler_sum_empty(left, weight));
   apply(adler_sum_empty(right, weight));
   have n == 0 by deduce(0 <= n, n <= 0);
   rewrite(n, 0);
   rewrite(adler_byte_sum(left, 0), 0);
   rewrite(adler_byte_sum(right, 0), 0);
   rewrite(adler_weighted_sum(left, 0, weight), 0);
   rewrite(adler_weighted_sum(right, 0, weight), 0);
   all { (0 : Integer) == 0 => { close(); } (0 : Integer) == 0 => { close(); } }
  } else {
   have 0 < n;
   have 0 <= to_integer(n - 1) by deduce(0 < n);
   have to_integer(n - 1) < to_integer(n) by deduce(0 < n);
   have to_integer(n - 1) <= to_integer(bound) by deduce(n <= bound, 0 < n);
   have to_integer(n - 1) < to_integer(bound) by deduce(n <= bound, 0 < n);
   apply(ih(n - 1));
   have 0 <= (n - 1) and (n - 1) < bound;
   instantiate(forall (k: int32) { 0 <= k and k < bound implies left[k] == right[k] }, n - 1);
   apply(adler_sum_append(left, n));
   apply(adler_sum_append(right, n));
   apply(adler_weighted_append(left, n, weight));
   apply(adler_weighted_append(right, n, weight));
   all {
       adler_byte_sum(left, n) == adler_byte_sum(right, n) => {
           rewrite(adler_byte_sum(left, n), adler_byte_sum(left, n - 1) + to_integer(left[n - 1] as int32));
           rewrite(adler_byte_sum(right, n), adler_byte_sum(right, n - 1) + to_integer(right[n - 1] as int32));
           rewrite(adler_byte_sum(left, n - 1), adler_byte_sum(right, n - 1));
           rewrite(left[n - 1], right[n - 1]);
           close();
       }
       adler_weighted_sum(left, n, weight) == adler_weighted_sum(right, n, weight) => {
           rewrite(adler_weighted_sum(left, n, weight), adler_weighted_sum(left, n - 1, weight) + (to_integer(weight) - to_integer(n - 1)) * to_integer(left[n - 1] as int32));
           rewrite(adler_weighted_sum(right, n, weight), adler_weighted_sum(right, n - 1, weight) + (to_integer(weight) - to_integer(n - 1)) * to_integer(right[n - 1] as int32));
           rewrite(adler_weighted_sum(left, n - 1, weight), adler_weighted_sum(right, n - 1, weight));
           rewrite(left[n - 1], right[n - 1]);
           close();
       }
   }
  }
 }
}

theorem adler_spec_extensional(left: uint8[], right: uint8[], length: int32, a0: Integer, b0: Integer) {
 requires 0 <= length;
 requires forall (k: int32) { 0 <= k and k < length implies left[k] == right[k] };
 ensures adler_spec_a(left, length, a0) == adler_spec_a(right, length, a0) and adler_spec_b(left, length, a0, b0) == adler_spec_b(right, length, a0, b0) by {
  apply(adler_sums_extensional(left, right, length, length, length));
  all {
      adler_spec_a(left, length, a0) == adler_spec_a(right, length, a0) => {
          reveal(adler_spec_a(left, length, a0));
          rewrite(adler_spec_a(left, length, a0), truncating_remainder(a0 + adler_byte_sum(left, length), 65521));
          reveal(adler_spec_a(right, length, a0));
          rewrite(adler_spec_a(right, length, a0), truncating_remainder(a0 + adler_byte_sum(right, length), 65521));
          rewrite(adler_byte_sum(left, length), adler_byte_sum(right, length));
          close();
      }
      adler_spec_b(left, length, a0, b0) == adler_spec_b(right, length, a0, b0) => {
          reveal(adler_spec_b(left, length, a0, b0));
          rewrite(adler_spec_b(left, length, a0, b0), truncating_remainder(b0 + to_integer(length) * a0 + adler_weighted_sum(left, length, length), 65521));
          reveal(adler_spec_b(right, length, a0, b0));
          rewrite(adler_spec_b(right, length, a0, b0), truncating_remainder(b0 + to_integer(length) * a0 + adler_weighted_sum(right, length, length), 65521));
          rewrite(adler_weighted_sum(left, length, length), adler_weighted_sum(right, length, length));
          close();
      }
  }
 }
}



import click::integer;

// Integer observations of the optimized four-lane state.
// Assemble after design/adler32/project/adler32-spec.click; every lemma is source-proved.
// These relations do not assume machine arithmetic is free of overflow.
// The computation must supply checked observations of its native operations.

function adler_lane_a(a: Integer, a0: Integer, a1: Integer, a2: Integer, a3: Integer) -> Integer {
 a + a0 + a1 + a2 + a3
}
// The original final recombination adds 6 * 65521 and subtracts
// lane weights 1, 2, 3. Keep this offset in the representative between
// batches; it vanishes after reduction. B representatives use Integer.
function adler_lane_b(b: Integer, a1: Integer, a2: Integer, a3: Integer, b0: Integer, b1: Integer, b2: Integer, b3: Integer) -> Integer {
 b + 4 * (b0 + b1 + b2 + b3) + 393126 - a1 - 2 * a2 - 3 * a3
}
theorem adler_four_lane_state_step(a: Integer, b: Integer, a0: Integer, a1: Integer, a2: Integer, a3: Integer, b0: Integer, b1: Integer, b2: Integer, b3: Integer, v0: Integer, v1: Integer, v2: Integer, v3: Integer) {
 ensures adler_lane_a(a, a0 + v0, a1 + v1, a2 + v2, a3 + v3) == adler_lane_a(a, a0, a1, a2, a3) + v0 + v1 + v2 + v3 by {
  reveal(adler_lane_a(a, a0 + v0, a1 + v1, a2 + v2, a3 + v3));
  rewrite(adler_lane_a(a, a0 + v0, a1 + v1, a2 + v2, a3 + v3), a + (a0 + v0) + (a1 + v1) + (a2 + v2) + (a3 + v3));
  reveal(adler_lane_a(a, a0, a1, a2, a3));
  rewrite(adler_lane_a(a, a0, a1, a2, a3), a + a0 + a1 + a2 + a3);
  deduce();
 }
 ensures adler_lane_b(b + 4 * a, a1 + v1, a2 + v2, a3 + v3, b0 + a0 + v0, b1 + a1 + v1, b2 + a2 + v2, b3 + a3 + v3) == adler_lane_b(b, a1, a2, a3, b0, b1, b2, b3) + 4 * adler_lane_a(a, a0, a1, a2, a3) + 4 * v0 + 3 * v1 + 2 * v2 + v3 by {
  reveal(adler_lane_b(b + 4 * a, a1 + v1, a2 + v2, a3 + v3, b0 + a0 + v0, b1 + a1 + v1, b2 + a2 + v2, b3 + a3 + v3));
  rewrite(adler_lane_b(b + 4 * a, a1 + v1, a2 + v2, a3 + v3, b0 + a0 + v0, b1 + a1 + v1, b2 + a2 + v2, b3 + a3 + v3), (b + 4 * a) + 4 * ((b0 + a0 + v0) + (b1 + a1 + v1) + (b2 + a2 + v2) + (b3 + a3 + v3)) + 393126 - (a1 + v1) - 2 * (a2 + v2) - 3 * (a3 + v3));
  reveal(adler_lane_b(b, a1, a2, a3, b0, b1, b2, b3));
  rewrite(adler_lane_b(b, a1, a2, a3, b0, b1, b2, b3), b + 4 * (b0 + b1 + b2 + b3) + 393126 - a1 - 2 * a2 - 3 * a3);
  reveal(adler_lane_a(a, a0, a1, a2, a3));
  rewrite(adler_lane_a(a, a0, a1, a2, a3), a + a0 + a1 + a2 + a3);
  have (b0 + a0 + v0) + (b1 + a1 + v1) + (b2 + a2 + v2) + (b3 + a3 + v3) ==
       (b0 + b1 + b2 + b3) + (a0 + a1 + a2 + a3) + (v0 + v1 + v2 + v3) by deduce();
  rewrite((b0 + a0 + v0) + (b1 + a1 + v1) + (b2 + a2 + v2) + (b3 + a3 + v3), (b0 + b1 + b2 + b3) + (a0 + a1 + a2 + a3) + (v0 + v1 + v2 + v3));
  have 4 * ((b0 + b1 + b2 + b3) + (a0 + a1 + a2 + a3) + (v0 + v1 + v2 + v3)) ==
       4 * (b0 + b1 + b2 + b3) + 4 * (a0 + a1 + a2 + a3) + 4 * (v0 + v1 + v2 + v3) by deduce();
  rewrite(4 * ((b0 + b1 + b2 + b3) + (a0 + a1 + a2 + a3) + (v0 + v1 + v2 + v3)),
          4 * (b0 + b1 + b2 + b3) + 4 * (a0 + a1 + a2 + a3) + 4 * (v0 + v1 + v2 + v3));
  have 4 * (a + a0 + a1 + a2 + a3) == 4 * a + 4 * (a0 + a1 + a2 + a3) by deduce();
  rewrite(4 * (a + a0 + a1 + a2 + a3), 4 * a + 4 * (a0 + a1 + a2 + a3));
  deduce();
 }
}

theorem adler_lane_a_reduction(a: Integer, a0: Integer, a1: Integer, a2: Integer, a3: Integer) {
 requires 0 <= a;
 requires 0 <= a0;
 requires 0 <= a1;
 requires 0 <= a2;
 requires 0 <= a3;
 ensures truncating_remainder(adler_lane_a(a, a0, a1, a2, a3), 65521) == truncating_remainder(adler_lane_a(a, truncating_remainder(a0, 65521), truncating_remainder(a1, 65521), truncating_remainder(a2, 65521), truncating_remainder(a3, 65521)), 65521) by {
  apply(integer::truncation_identity(a0, 65521));
  apply(integer::nonnegative_dividend_remainder(a0, 65521));
  apply(integer::truncation_identity(a1, 65521));
  apply(integer::nonnegative_dividend_remainder(a1, 65521));
  apply(integer::truncation_identity(a2, 65521));
  apply(integer::nonnegative_dividend_remainder(a2, 65521));
  apply(integer::truncation_identity(a3, 65521));
  apply(integer::nonnegative_dividend_remainder(a3, 65521));
  have 0 <= adler_lane_a(a, a0, a1, a2, a3) by { reveal(adler_lane_a(a, a0, a1, a2, a3)); rewrite(adler_lane_a(a, a0, a1, a2, a3), a + a0 + a1 + a2 + a3); deduce(0 <= a, 0 <= a0, 0 <= a1, 0 <= a2, 0 <= a3); }
  have 0 <= adler_lane_a(a, truncating_remainder(a0, 65521), truncating_remainder(a1, 65521), truncating_remainder(a2, 65521), truncating_remainder(a3, 65521)) by { reveal(adler_lane_a(a, truncating_remainder(a0, 65521), truncating_remainder(a1, 65521), truncating_remainder(a2, 65521), truncating_remainder(a3, 65521))); rewrite(adler_lane_a(a, truncating_remainder(a0, 65521), truncating_remainder(a1, 65521), truncating_remainder(a2, 65521), truncating_remainder(a3, 65521)), a + truncating_remainder(a0, 65521) + truncating_remainder(a1, 65521) + truncating_remainder(a2, 65521) + truncating_remainder(a3, 65521)); deduce(0 <= a, 0 <= truncating_remainder(a0, 65521), 0 <= truncating_remainder(a1, 65521), 0 <= truncating_remainder(a2, 65521), 0 <= truncating_remainder(a3, 65521)); }
  have adler_lane_a(a, a0, a1, a2, a3) == adler_lane_a(a, truncating_remainder(a0, 65521), truncating_remainder(a1, 65521), truncating_remainder(a2, 65521), truncating_remainder(a3, 65521)) + 65521 * (truncating_quotient(a0, 65521) + truncating_quotient(a1, 65521) + truncating_quotient(a2, 65521) + truncating_quotient(a3, 65521)) by { reveal(adler_lane_a(a, a0, a1, a2, a3)); rewrite(adler_lane_a(a, a0, a1, a2, a3), a + a0 + a1 + a2 + a3); reveal(adler_lane_a(a, truncating_remainder(a0, 65521), truncating_remainder(a1, 65521), truncating_remainder(a2, 65521), truncating_remainder(a3, 65521))); rewrite(adler_lane_a(a, truncating_remainder(a0, 65521), truncating_remainder(a1, 65521), truncating_remainder(a2, 65521), truncating_remainder(a3, 65521)), a + truncating_remainder(a0, 65521) + truncating_remainder(a1, 65521) + truncating_remainder(a2, 65521) + truncating_remainder(a3, 65521)); deduce(a0 == truncating_quotient(a0, 65521) * 65521 + truncating_remainder(a0, 65521), a1 == truncating_quotient(a1, 65521) * 65521 + truncating_remainder(a1, 65521), a2 == truncating_quotient(a2, 65521) * 65521 + truncating_remainder(a2, 65521), a3 == truncating_quotient(a3, 65521) * 65521 + truncating_remainder(a3, 65521)); }
  apply(adler_residue_congruent(adler_lane_a(a, a0, a1, a2, a3), adler_lane_a(a, truncating_remainder(a0, 65521), truncating_remainder(a1, 65521), truncating_remainder(a2, 65521), truncating_remainder(a3, 65521)), truncating_quotient(a0, 65521) + truncating_quotient(a1, 65521) + truncating_quotient(a2, 65521) + truncating_quotient(a3, 65521)));
  close();
 }
}

// Reducing A lanes can increase this representative. The congruence
// witness may therefore be negative, even though every lane is unsigned.
// The old representative must be nonnegative for truncating remainder.
theorem adler_lane_b_reduction(b: Integer, a1: Integer, a2: Integer, a3: Integer, b0: Integer, b1: Integer, b2: Integer, b3: Integer) {
 requires 0 <= b;
 requires 0 <= a1;
 requires 0 <= a2;
 requires 0 <= a3;
 requires 0 <= b0;
 requires 0 <= b1;
 requires 0 <= b2;
 requires 0 <= b3;
 requires 0 <= adler_lane_b(b, a1, a2, a3, b0, b1, b2, b3);
 ensures truncating_remainder(adler_lane_b(b, a1, a2, a3, b0, b1, b2, b3), 65521) == truncating_remainder(adler_lane_b(truncating_remainder(b, 65521), truncating_remainder(a1, 65521), truncating_remainder(a2, 65521), truncating_remainder(a3, 65521), truncating_remainder(b0, 65521), truncating_remainder(b1, 65521), truncating_remainder(b2, 65521), truncating_remainder(b3, 65521)), 65521) by {
  apply(integer::truncation_identity(b, 65521));
  apply(integer::nonnegative_dividend_remainder(b, 65521));
  apply(integer::truncation_identity(a1, 65521));
  apply(integer::nonnegative_dividend_remainder(a1, 65521));
  apply(integer::truncation_identity(a2, 65521));
  apply(integer::nonnegative_dividend_remainder(a2, 65521));
  apply(integer::truncation_identity(a3, 65521));
  apply(integer::nonnegative_dividend_remainder(a3, 65521));
  apply(integer::truncation_identity(b0, 65521));
  apply(integer::nonnegative_dividend_remainder(b0, 65521));
  apply(integer::truncation_identity(b1, 65521));
  apply(integer::nonnegative_dividend_remainder(b1, 65521));
  apply(integer::truncation_identity(b2, 65521));
  apply(integer::nonnegative_dividend_remainder(b2, 65521));
  apply(integer::truncation_identity(b3, 65521));
  apply(integer::nonnegative_dividend_remainder(b3, 65521));
  apply(integer::positive_divisor_remainder_upper(a1, 65521));
  have truncating_remainder(a1, 65521) <= 65520 by { deduce(truncating_remainder(a1, 65521) <= 65521 - 1); }
  apply(integer::positive_divisor_remainder_upper(a2, 65521));
  have truncating_remainder(a2, 65521) <= 65520 by { deduce(truncating_remainder(a2, 65521) <= 65521 - 1); }
  apply(integer::positive_divisor_remainder_upper(a3, 65521));
  have truncating_remainder(a3, 65521) <= 65520 by { deduce(truncating_remainder(a3, 65521) <= 65521 - 1); }
  have 0 <= truncating_remainder(b, 65521) + 4 * (truncating_remainder(b0, 65521) + truncating_remainder(b1, 65521) + truncating_remainder(b2, 65521) + truncating_remainder(b3, 65521)) by { deduce(0 <= truncating_remainder(b, 65521), 0 <= truncating_remainder(b0, 65521), 0 <= truncating_remainder(b1, 65521), 0 <= truncating_remainder(b2, 65521), 0 <= truncating_remainder(b3, 65521)); }
  have truncating_remainder(a1, 65521) + 2 * truncating_remainder(a2, 65521) + 3 * truncating_remainder(a3, 65521) <= 393120 by { deduce(truncating_remainder(a1, 65521) <= 65520, truncating_remainder(a2, 65521) <= 65520, truncating_remainder(a3, 65521) <= 65520); }
  have 0 <= adler_lane_b(truncating_remainder(b, 65521), truncating_remainder(a1, 65521), truncating_remainder(a2, 65521), truncating_remainder(a3, 65521), truncating_remainder(b0, 65521), truncating_remainder(b1, 65521), truncating_remainder(b2, 65521), truncating_remainder(b3, 65521)) by { reveal(adler_lane_b(truncating_remainder(b, 65521), truncating_remainder(a1, 65521), truncating_remainder(a2, 65521), truncating_remainder(a3, 65521), truncating_remainder(b0, 65521), truncating_remainder(b1, 65521), truncating_remainder(b2, 65521), truncating_remainder(b3, 65521))); rewrite(adler_lane_b(truncating_remainder(b, 65521), truncating_remainder(a1, 65521), truncating_remainder(a2, 65521), truncating_remainder(a3, 65521), truncating_remainder(b0, 65521), truncating_remainder(b1, 65521), truncating_remainder(b2, 65521), truncating_remainder(b3, 65521)), truncating_remainder(b, 65521) + 4 * (truncating_remainder(b0, 65521) + truncating_remainder(b1, 65521) + truncating_remainder(b2, 65521) + truncating_remainder(b3, 65521)) + 393126 - truncating_remainder(a1, 65521) - 2 * truncating_remainder(a2, 65521) - 3 * truncating_remainder(a3, 65521)); deduce(0 <= truncating_remainder(b, 65521) + 4 * (truncating_remainder(b0, 65521) + truncating_remainder(b1, 65521) + truncating_remainder(b2, 65521) + truncating_remainder(b3, 65521)), truncating_remainder(a1, 65521) + 2 * truncating_remainder(a2, 65521) + 3 * truncating_remainder(a3, 65521) <= 393120); }
  // Combine the lane reductions before proving congruence of the full expression.
  have b0 + b1 + b2 + b3 == (truncating_remainder(b0, 65521) + truncating_remainder(b1, 65521)
    + truncating_remainder(b2, 65521) + truncating_remainder(b3, 65521)) + 65521 * (truncating_quotient(b0,
    65521) + truncating_quotient(b1, 65521) + truncating_quotient(b2, 65521) + truncating_quotient(b3,
    65521)) by {
   deduce(
    b0 == truncating_quotient(b0, 65521) * 65521 + truncating_remainder(b0, 65521),
    b1 == truncating_quotient(b1, 65521) * 65521 + truncating_remainder(b1, 65521),
    b2 == truncating_quotient(b2, 65521) * 65521 + truncating_remainder(b2, 65521),
    b3 == truncating_quotient(b3, 65521) * 65521 + truncating_remainder(b3, 65521)
   );
  }
  have a1 + 2 * a2 + 3 * a3 == (truncating_remainder(a1, 65521) + 2 * truncating_remainder(a2, 65521)
    + 3 * truncating_remainder(a3, 65521)) + 65521 * (truncating_quotient(a1, 65521)
    + 2 * truncating_quotient(a2, 65521) + 3 * truncating_quotient(a3, 65521)) by {
   deduce(
    a1 == truncating_quotient(a1, 65521) * 65521 + truncating_remainder(a1, 65521),
    a2 == truncating_quotient(a2, 65521) * 65521 + truncating_remainder(a2, 65521),
    a3 == truncating_quotient(a3, 65521) * 65521 + truncating_remainder(a3, 65521)
   );
  }
  have adler_lane_b(b, a1, a2, a3, b0, b1, b2, b3) == b + 4 * (b0 + b1 + b2 + b3) + 393126 - (a1 + 2 * a2
    + 3 * a3) by {
   reveal(adler_lane_b(b, a1, a2, a3, b0, b1, b2, b3));
   rewrite(adler_lane_b(b, a1, a2, a3, b0, b1, b2, b3), b + 4 * (b0 + b1 + b2 + b3) + 393126 - a1 - 2 * a2 - 3 * a3);
   deduce();
  }
  have adler_lane_b(truncating_remainder(b, 65521), truncating_remainder(a1, 65521), truncating_remainder(a2,
    65521), truncating_remainder(a3, 65521), truncating_remainder(b0, 65521), truncating_remainder(b1,
    65521), truncating_remainder(b2, 65521), truncating_remainder(b3, 65521)) == truncating_remainder(b,
    65521) + 4 * (truncating_remainder(b0, 65521) + truncating_remainder(b1, 65521)
    + truncating_remainder(b2, 65521) + truncating_remainder(b3, 65521)) + 393126 - (truncating_remainder(a1,
    65521) + 2 * truncating_remainder(a2, 65521) + 3 * truncating_remainder(a3, 65521)) by {
   reveal(adler_lane_b(truncating_remainder(b, 65521), truncating_remainder(a1, 65521),
     truncating_remainder(a2, 65521), truncating_remainder(a3, 65521), truncating_remainder(b0, 65521),
     truncating_remainder(b1, 65521), truncating_remainder(b2, 65521), truncating_remainder(b3, 65521)));
   rewrite(adler_lane_b(truncating_remainder(b, 65521), truncating_remainder(a1, 65521),
     truncating_remainder(a2, 65521), truncating_remainder(a3, 65521), truncating_remainder(b0, 65521),
     truncating_remainder(b1, 65521), truncating_remainder(b2, 65521), truncating_remainder(b3, 65521)),
     truncating_remainder(b, 65521) + 4 * (truncating_remainder(b0, 65521) + truncating_remainder(b1, 65521)
     + truncating_remainder(b2, 65521) + truncating_remainder(b3, 65521)) + 393126 - truncating_remainder(a1, 65521)
     - 2 * truncating_remainder(a2, 65521) - 3 * truncating_remainder(a3, 65521));
   deduce();
  }
  have adler_lane_b(b, a1, a2, a3, b0, b1, b2, b3) == adler_lane_b(truncating_remainder(b, 65521),
    truncating_remainder(a1, 65521), truncating_remainder(a2, 65521), truncating_remainder(a3, 65521),
    truncating_remainder(b0, 65521), truncating_remainder(b1, 65521), truncating_remainder(b2, 65521),
    truncating_remainder(b3, 65521)) + 65521 * (truncating_quotient(b, 65521) + 4 * (truncating_quotient(b0,
    65521) + truncating_quotient(b1, 65521) + truncating_quotient(b2, 65521) + truncating_quotient(b3,
    65521)) - truncating_quotient(a1, 65521) - 2 * truncating_quotient(a2, 65521)
    - 3 * truncating_quotient(a3, 65521)) by {
   rewrite(adler_lane_b(b, a1, a2, a3, b0, b1, b2, b3), b + 4 * (b0 + b1 + b2 + b3) + 393126 - (a1 + 2 * a2
     + 3 * a3));
   rewrite(adler_lane_b(truncating_remainder(b, 65521), truncating_remainder(a1, 65521),
     truncating_remainder(a2, 65521), truncating_remainder(a3, 65521), truncating_remainder(b0, 65521),
     truncating_remainder(b1, 65521), truncating_remainder(b2, 65521), truncating_remainder(b3, 65521)),
     truncating_remainder(b, 65521) + 4 * (truncating_remainder(b0, 65521) + truncating_remainder(b1,
     65521) + truncating_remainder(b2, 65521) + truncating_remainder(b3, 65521)) + 393126
     - (truncating_remainder(a1, 65521) + 2 * truncating_remainder(a2, 65521) + 3 * truncating_remainder(a3,
     65521)));
   rewrite(b0 + b1 + b2 + b3, (truncating_remainder(b0, 65521) + truncating_remainder(b1, 65521)
     + truncating_remainder(b2, 65521) + truncating_remainder(b3, 65521)) + 65521 * (truncating_quotient(b0,
     65521) + truncating_quotient(b1, 65521) + truncating_quotient(b2, 65521) + truncating_quotient(b3,
     65521)));
   rewrite(a1 + 2 * a2 + 3 * a3, (truncating_remainder(a1, 65521) + 2 * truncating_remainder(a2, 65521)
     + 3 * truncating_remainder(a3, 65521)) + 65521 * (truncating_quotient(a1, 65521)
     + 2 * truncating_quotient(a2, 65521) + 3 * truncating_quotient(a3, 65521)));
   deduce(
    b == truncating_quotient(b, 65521) * 65521 + truncating_remainder(b, 65521)
   );
  }
  apply(adler_residue_congruent(adler_lane_b(b, a1, a2, a3, b0, b1, b2, b3), adler_lane_b(truncating_remainder(b, 65521), truncating_remainder(a1, 65521), truncating_remainder(a2, 65521), truncating_remainder(a3, 65521), truncating_remainder(b0, 65521), truncating_remainder(b1, 65521), truncating_remainder(b2, 65521), truncating_remainder(b3, 65521)), truncating_quotient(b, 65521) + 4 * (truncating_quotient(b0, 65521) + truncating_quotient(b1, 65521) + truncating_quotient(b2, 65521) + truncating_quotient(b3, 65521)) - truncating_quotient(a1, 65521) - 2 * truncating_quotient(a2, 65521) - 3 * truncating_quotient(a3, 65521)));
  close();
 }
}

theorem adler_prefix_a_step_four(bytes: uint8[], n: int32, seed: Integer, representative: Integer) {
 requires 0 <= n;
 requires n <= 2147483643;
 requires 0 <= seed;
 requires 0 <= representative;
 requires truncating_remainder(representative, 65521) == adler_spec_a(bytes, n, seed);
 ensures truncating_remainder(representative + (to_integer(bytes[n] as int32) + to_integer(bytes[n + 1] as int32) + to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32)), 65521) == adler_spec_a(bytes, n + 4, seed) by {
  have n <= 2147483646 by deduce(n <= 2147483643);
  have n <= 2147483645 by deduce(n <= 2147483643);
  have n <= 2147483644 by deduce(n <= 2147483643);
  apply(adler_sum_nonnegative(bytes, n));
  have 0 <= (seed + adler_byte_sum(bytes, n)) by deduce(0 <= seed, 0 <= adler_byte_sum(bytes, n));
  have defined(n + 1) by deduce(0 <= n, n <= 2147483643);
  have defined(n + 2) by deduce(0 <= n, n <= 2147483643);
  have defined(n + 3) by deduce(0 <= n, n <= 2147483643);
  apply(adler_byte_bounds(bytes[n]));
  apply(adler_byte_bounds(bytes[n + 1]));
  apply(adler_byte_bounds(bytes[n + 2]));
  apply(adler_byte_bounds(bytes[n + 3]));
  have 0 <= (to_integer(bytes[n] as int32) + to_integer(bytes[n + 1] as int32) + to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32)) by { deduce(0 <= to_integer(bytes[n] as int32), 0 <= to_integer(bytes[n + 1] as int32), 0 <= to_integer(bytes[n + 2] as int32), 0 <= to_integer(bytes[n + 3] as int32)); }
  apply(adler_residue_add(representative, (to_integer(bytes[n] as int32) + to_integer(bytes[n + 1] as int32) + to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32))));
  apply(adler_residue_add((seed + adler_byte_sum(bytes, n)), (to_integer(bytes[n] as int32) + to_integer(bytes[n + 1] as int32) + to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32))));
  apply(adler_sum_append_four(bytes, n));
  have truncating_remainder(representative, 65521) == truncating_remainder((seed + adler_byte_sum(bytes, n)), 65521) by { rewrite(truncating_remainder(representative, 65521), adler_spec_a(bytes, n, seed)); reveal(adler_spec_a(bytes, n, seed)); close(); }
  have seed + adler_byte_sum(bytes, n + 4) == (seed + adler_byte_sum(bytes, n)) + (to_integer(bytes[n] as int32) + to_integer(bytes[n + 1] as int32) + to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32)) by { rewrite(adler_byte_sum(bytes, n + 4), adler_byte_sum(bytes, n) + to_integer(bytes[n] as int32) + to_integer(bytes[n + 1] as int32) + to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32)); deduce(); }
  reveal(adler_spec_a(bytes, n + 4, seed));
  rewrite(adler_spec_a(bytes, n + 4, seed), truncating_remainder(seed + adler_byte_sum(bytes, n + 4), 65521));
  rewrite(seed + adler_byte_sum(bytes, n + 4), (seed + adler_byte_sum(bytes, n)) + (to_integer(bytes[n] as int32) + to_integer(bytes[n + 1] as int32) + to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32)));
  rewrite(truncating_remainder(representative + (to_integer(bytes[n] as int32) + to_integer(bytes[n + 1] as int32) + to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32)), 65521), truncating_remainder(truncating_remainder(representative, 65521) + truncating_remainder((to_integer(bytes[n] as int32) + to_integer(bytes[n + 1] as int32) + to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32)), 65521), 65521));
  rewrite(truncating_remainder((seed + adler_byte_sum(bytes, n)) + (to_integer(bytes[n] as int32) + to_integer(bytes[n + 1] as int32) + to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32)), 65521), truncating_remainder(truncating_remainder((seed + adler_byte_sum(bytes, n)), 65521) + truncating_remainder((to_integer(bytes[n] as int32) + to_integer(bytes[n + 1] as int32) + to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32)), 65521), 65521));
  rewrite(truncating_remainder(representative, 65521), truncating_remainder((seed + adler_byte_sum(bytes, n)), 65521));
  close();
 }
}

theorem adler_prefix_a_step_one(bytes: uint8[], n: int32, seed: Integer, representative: Integer) {
 requires 0 <= n;
 requires n <= 2147483646;
 requires 0 <= seed;
 requires 0 <= representative;
 requires truncating_remainder(representative, 65521) == adler_spec_a(bytes, n, seed);
 ensures truncating_remainder(representative + to_integer(bytes[n] as int32), 65521) == adler_spec_a(bytes, n + 1, seed) by {
  apply(adler_sum_nonnegative(bytes, n));
  apply(adler_byte_bounds(bytes[n]));
  have 0 <= seed + adler_byte_sum(bytes, n) by deduce(0 <= seed, 0 <= adler_byte_sum(bytes, n));
  apply(adler_residue_add(representative, to_integer(bytes[n] as int32)));
  apply(adler_residue_add(seed + adler_byte_sum(bytes, n), to_integer(bytes[n] as int32)));
  have defined(n + 1) by deduce(0 <= n, n <= 2147483646);
  have 0 < to_integer(n + 1) by deduce(0 <= n, n <= 2147483646);
  apply(adler_sum_append(bytes, n + 1));
  have adler_byte_sum(bytes, n + 1) == adler_byte_sum(bytes, n) + to_integer(bytes[n] as int32) by { rewrite(adler_byte_sum(bytes, n + 1), adler_byte_sum(bytes, n + 1 - 1) + to_integer(bytes[n + 1 - 1] as int32)); close(); }
  have truncating_remainder(representative, 65521) == truncating_remainder(seed + adler_byte_sum(bytes, n), 65521) by { rewrite(truncating_remainder(representative, 65521), adler_spec_a(bytes, n, seed)); reveal(adler_spec_a(bytes, n, seed)); close(); }
  reveal(adler_spec_a(bytes, n + 1, seed));
  rewrite(adler_spec_a(bytes, n + 1, seed), truncating_remainder(seed + adler_byte_sum(bytes, n + 1), 65521));
  rewrite(adler_byte_sum(bytes, n + 1), adler_byte_sum(bytes, n) + to_integer(bytes[n] as int32));
  have seed + (adler_byte_sum(bytes, n) + to_integer(bytes[n] as int32)) == (seed + adler_byte_sum(bytes, n)) + to_integer(bytes[n] as int32) by deduce();
  rewrite(seed + (adler_byte_sum(bytes, n) + to_integer(bytes[n] as int32)), (seed + adler_byte_sum(bytes, n)) + to_integer(bytes[n] as int32));
  rewrite(truncating_remainder(representative + to_integer(bytes[n] as int32), 65521), truncating_remainder(truncating_remainder(representative, 65521) + truncating_remainder(to_integer(bytes[n] as int32), 65521), 65521));
  rewrite(truncating_remainder((seed + adler_byte_sum(bytes, n)) + to_integer(bytes[n] as int32), 65521), truncating_remainder(truncating_remainder(seed + adler_byte_sum(bytes, n), 65521) + truncating_remainder(to_integer(bytes[n] as int32), 65521), 65521));
  rewrite(truncating_remainder(representative, 65521), truncating_remainder(seed + adler_byte_sum(bytes, n), 65521));
  close();
 }
}

theorem adler_representative_delta(value: Integer, other: Integer) {
 requires truncating_remainder(value, 65521) == truncating_remainder(other, 65521);
 ensures value == other + 65521 * (truncating_quotient(value, 65521) - truncating_quotient(other, 65521)) by {
  apply(integer::truncation_identity(value, 65521));
  apply(integer::truncation_identity(other, 65521));
  deduce(
   value == truncating_quotient(value, 65521) * 65521 + truncating_remainder(value, 65521),
   other == truncating_quotient(other, 65521) * 65521 + truncating_remainder(other, 65521),
   truncating_remainder(value, 65521) == truncating_remainder(other, 65521)
  );
 }
}

theorem adler_prefix_b_step_four(bytes: uint8[], n: int32, a_seed: Integer, b_seed: Integer, a_rep: Integer, b_rep: Integer) {
 requires 0 <= n;
 requires n <= 2147483643;
 requires 0 <= a_seed;
 requires a_seed <= 65520;
 requires 0 <= b_seed;
 requires 0 <= a_rep;
 requires 0 <= b_rep;
 requires truncating_remainder(a_rep, 65521) == adler_spec_a(bytes, n, a_seed);
 requires truncating_remainder(b_rep, 65521) == adler_spec_b(bytes, n, a_seed, b_seed);
 ensures truncating_remainder((b_rep + 4 * a_rep + (4 * to_integer(bytes[n] as int32) + 3 * to_integer(bytes[n + 1] as int32) + 2 * to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32))), 65521) == adler_spec_b(bytes, n + 4, a_seed, b_seed) by {
  have n <= 2147483646 by deduce(n <= 2147483643);
  have n <= 2147483645 by deduce(n <= 2147483643);
  have n <= 2147483644 by deduce(n <= 2147483643);
  apply(adler_sum_nonnegative(bytes, n));
  apply(adler_weighted_nonnegative(bytes, n));
  apply(adler_weighted_append_four(bytes, n));
  have defined(n + 4) by deduce(0 <= n, n <= 2147483643);
  have to_integer(n + 4) == to_integer(n) + to_integer(4);
  have 0 <= to_integer(n) by close();
  apply(integer::multiply_order_nonnegative(0, to_integer(n), a_seed));
  have 0 <= to_integer(n) * a_seed by close();
  have 0 <= (a_seed + adler_byte_sum(bytes, n)) by deduce(0 <= a_seed, 0 <= adler_byte_sum(bytes, n));
  have 0 <= b_seed + to_integer(n) * a_seed by deduce(0 <= b_seed, 0 <= to_integer(n) * a_seed);
  have 0 <= (b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)) by deduce(0 <= b_seed + to_integer(n) * a_seed, 0 <= adler_weighted_sum(bytes, n, n));
  have defined(n + 1) by deduce(0 <= n, n <= 2147483643);
  have defined(n + 2) by deduce(0 <= n, n <= 2147483643);
  have defined(n + 3) by deduce(0 <= n, n <= 2147483643);
  apply(adler_byte_bounds(bytes[n]));
  apply(adler_byte_bounds(bytes[n + 1]));
  apply(adler_byte_bounds(bytes[n + 2]));
  apply(adler_byte_bounds(bytes[n + 3]));
  have 0 <= (4 * to_integer(bytes[n] as int32) + 3 * to_integer(bytes[n + 1] as int32)) by deduce(0 <= to_integer(bytes[n] as int32), 0 <= to_integer(bytes[n + 1] as int32));
  have 0 <= ((4 * to_integer(bytes[n] as int32) + 3 * to_integer(bytes[n + 1] as int32)) + 2 * to_integer(bytes[n + 2] as int32)) by deduce(0 <= (4 * to_integer(bytes[n] as int32) + 3 * to_integer(bytes[n + 1] as int32)), 0 <= to_integer(bytes[n + 2] as int32));
  have 0 <= (4 * to_integer(bytes[n] as int32) + 3 * to_integer(bytes[n + 1] as int32) + 2 * to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32)) by deduce(0 <= ((4 * to_integer(bytes[n] as int32) + 3 * to_integer(bytes[n + 1] as int32)) + 2 * to_integer(bytes[n + 2] as int32)), 0 <= to_integer(bytes[n + 3] as int32));
  have (to_integer(n) + to_integer(4)) * a_seed == to_integer(n) * a_seed + 4 * a_seed by { deduce(); }
  have (b_seed + to_integer(n + 4) * a_seed + adler_weighted_sum(bytes, n + 4, n + 4)) == (b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)) + 4 * (a_seed + adler_byte_sum(bytes, n)) + (4 * to_integer(bytes[n] as int32) + 3 * to_integer(bytes[n + 1] as int32) + 2 * to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32)) by {
   rewrite(to_integer(n + 4), to_integer(n) + to_integer(4));
   rewrite((to_integer(n) + to_integer(4)) * a_seed, to_integer(n) * a_seed + 4 * a_seed);
   rewrite(adler_weighted_sum(bytes, n + 4, n + 4), adler_weighted_sum(bytes, n, n) + 4 * adler_byte_sum(bytes, n) + 4 * to_integer(bytes[n] as int32) + 3 * to_integer(bytes[n + 1] as int32) + 2 * to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32)); deduce();
  }
  have truncating_remainder(a_rep, 65521) == truncating_remainder((a_seed + adler_byte_sum(bytes, n)), 65521) by { rewrite(truncating_remainder(a_rep, 65521), adler_spec_a(bytes, n, a_seed)); reveal(adler_spec_a(bytes, n, a_seed)); close(); }
  have truncating_remainder(b_rep, 65521) == truncating_remainder((b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)), 65521) by { rewrite(truncating_remainder(b_rep, 65521), adler_spec_b(bytes, n, a_seed, b_seed)); reveal(adler_spec_b(bytes, n, a_seed, b_seed)); close(); }
  apply(adler_representative_delta(a_rep, (a_seed + adler_byte_sum(bytes, n))));
  apply(adler_representative_delta(b_rep, (b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n,
    n))));
  have (b_rep + 4 * a_rep + (4 * to_integer(bytes[n] as int32) + 3 * to_integer(bytes[n + 1] as int32)
    + 2 * to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32))) == (b_seed + to_integer(n
    + 4) * a_seed + adler_weighted_sum(bytes, n + 4, n + 4)) + 65521 * (truncating_quotient(b_rep, 65521)
    - truncating_quotient((b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)), 65521)
    + 4 * (truncating_quotient(a_rep, 65521) - truncating_quotient((a_seed + adler_byte_sum(bytes, n)),
    65521))) by {
   rewrite((b_seed + to_integer(n + 4) * a_seed + adler_weighted_sum(bytes, n + 4, n + 4)), (b_seed
     + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)) + 4 * (a_seed + adler_byte_sum(bytes, n))
     + (4 * to_integer(bytes[n] as int32) + 3 * to_integer(bytes[n + 1] as int32) + 2 * to_integer(bytes[n
     + 2] as int32) + to_integer(bytes[n + 3] as int32)));
   deduce(
    a_rep == (a_seed + adler_byte_sum(bytes, n)) + 65521 * (truncating_quotient(a_rep, 65521)
      - truncating_quotient((a_seed + adler_byte_sum(bytes, n)), 65521)),
    b_rep == (b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n))
      + 65521 * (truncating_quotient(b_rep, 65521) - truncating_quotient((b_seed + to_integer(n) * a_seed
      + adler_weighted_sum(bytes, n, n)), 65521))
   );
  }
  have 0 <= b_rep + 4 * a_rep by deduce(0 <= b_rep, 0 <= a_rep);
  have 0 <= (b_rep + 4 * a_rep + (4 * to_integer(bytes[n] as int32) + 3 * to_integer(bytes[n + 1] as int32) + 2 * to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32))) by deduce(0 <= b_rep + 4 * a_rep, 0 <= (4 * to_integer(bytes[n] as int32) + 3 * to_integer(bytes[n + 1] as int32) + 2 * to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32)));
  have 0 <= (b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)) + 4 * (a_seed + adler_byte_sum(bytes, n)) by deduce(0 <= (b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)), 0 <= (a_seed + adler_byte_sum(bytes, n)));
  have 0 <= (b_seed + to_integer(n + 4) * a_seed + adler_weighted_sum(bytes, n + 4, n + 4)) by { rewrite((b_seed + to_integer(n + 4) * a_seed + adler_weighted_sum(bytes, n + 4, n + 4)), (b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)) + 4 * (a_seed + adler_byte_sum(bytes, n)) + (4 * to_integer(bytes[n] as int32) + 3 * to_integer(bytes[n + 1] as int32) + 2 * to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32))); deduce(0 <= (b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)) + 4 * (a_seed + adler_byte_sum(bytes, n)), 0 <= (4 * to_integer(bytes[n] as int32) + 3 * to_integer(bytes[n + 1] as int32) + 2 * to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32))); }
  apply(adler_residue_congruent((b_rep + 4 * a_rep + (4 * to_integer(bytes[n] as int32) + 3 * to_integer(bytes[n + 1] as int32) + 2 * to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32))), (b_seed + to_integer(n + 4) * a_seed + adler_weighted_sum(bytes, n + 4, n + 4)), (truncating_quotient(b_rep, 65521) - truncating_quotient((b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)), 65521) + 4 * (truncating_quotient(a_rep, 65521) - truncating_quotient((a_seed + adler_byte_sum(bytes, n)), 65521)))));
  have adler_spec_b(bytes, n + 4, a_seed, b_seed) == truncating_remainder(b_seed + to_integer(n + 4) * a_seed + adler_weighted_sum(bytes, n + 4, n + 4), 65521) by { reveal(adler_spec_b(bytes, n + 4, a_seed, b_seed)); close(); }
  rewrite(adler_spec_b(bytes, n + 4, a_seed, b_seed), truncating_remainder(b_seed + to_integer(n + 4) * a_seed + adler_weighted_sum(bytes, n + 4, n + 4), 65521));
  deduce(truncating_remainder(b_rep + 4 * a_rep + (4 * to_integer(bytes[n] as int32) + 3 * to_integer(bytes[n + 1] as int32) + 2 * to_integer(bytes[n + 2] as int32) + to_integer(bytes[n + 3] as int32)), 65521) == truncating_remainder(b_seed + to_integer(n + 4) * a_seed + adler_weighted_sum(bytes, n + 4, n + 4), 65521));
 }
}
theorem adler_weighted_append_one(bytes: uint8[], n: int32) {
 requires 0 <= n;
 requires n <= 2147483646;
 ensures adler_weighted_sum(bytes, n + 1, n + 1) == adler_weighted_sum(bytes, n, n) + adler_byte_sum(bytes, n) + to_integer(bytes[n] as int32) by {
  have 0 < to_integer(n + 1) by deduce(0 <= n, n <= 2147483646);
  have to_integer((n + 1) - 1) == to_integer(n) by deduce(0 <= n, n <= 2147483646);
  have defined(n + 1) by deduce(0 <= n, n <= 2147483646);
  apply(adler_weighted_prefix_step(bytes, n + 1));
  apply(adler_sum_append(bytes, n + 1));
  rewrite(adler_weighted_sum(bytes, n + 1, n + 1), adler_weighted_sum(bytes, (n + 1) - 1, (n + 1) - 1) + adler_byte_sum(bytes, n + 1));
  rewrite(adler_byte_sum(bytes, n + 1), adler_byte_sum(bytes, (n + 1) - 1) + to_integer(bytes[(n + 1) - 1] as int32));
  rewrite(to_integer((n + 1) - 1), to_integer(n));
  close();
 }
}

theorem adler_prefix_b_step_one(bytes: uint8[], n: int32, a_seed: Integer, b_seed: Integer, a_rep: Integer, b_rep: Integer) {
 requires 0 <= n;
 requires n <= 2147483646;
 requires 0 <= a_seed;
 requires a_seed <= 65520;
 requires 0 <= b_seed;
 requires 0 <= a_rep;
 requires 0 <= b_rep;
 requires truncating_remainder(a_rep, 65521) == adler_spec_a(bytes, n, a_seed);
 requires truncating_remainder(b_rep, 65521) == adler_spec_b(bytes, n, a_seed, b_seed);
 ensures truncating_remainder((b_rep + a_rep + to_integer(bytes[n] as int32)), 65521) == adler_spec_b(bytes, n + 1, a_seed, b_seed) by {
  apply(adler_sum_nonnegative(bytes, n));
  apply(adler_weighted_nonnegative(bytes, n));
  apply(adler_weighted_append_one(bytes, n));
  have defined(n + 1) by deduce(0 <= n, n <= 2147483646);
  have to_integer(n + 1) == to_integer(n) + to_integer(1);
  have 0 <= to_integer(n) by close();
  apply(integer::multiply_order_nonnegative(0, to_integer(n), a_seed));
  have 0 <= to_integer(n) * a_seed by close();
  have 0 <= (a_seed + adler_byte_sum(bytes, n)) by deduce(0 <= a_seed, 0 <= adler_byte_sum(bytes, n));
  have 0 <= b_seed + to_integer(n) * a_seed by deduce(0 <= b_seed, 0 <= to_integer(n) * a_seed);
  have 0 <= (b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)) by deduce(0 <= b_seed + to_integer(n) * a_seed, 0 <= adler_weighted_sum(bytes, n, n));
  apply(adler_byte_bounds(bytes[n]));
  have (to_integer(n) + to_integer(1)) * a_seed == to_integer(n) * a_seed + a_seed by { deduce(); }
  have (b_seed + to_integer(n + 1) * a_seed + adler_weighted_sum(bytes, n + 1, n + 1)) == (b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)) + (a_seed + adler_byte_sum(bytes, n)) + to_integer(bytes[n] as int32) by {
   rewrite(to_integer(n + 1), to_integer(n) + to_integer(1));
   rewrite((to_integer(n) + to_integer(1)) * a_seed, to_integer(n) * a_seed + a_seed);
   rewrite(adler_weighted_sum(bytes, n + 1, n + 1), adler_weighted_sum(bytes, n, n) + adler_byte_sum(bytes, n) + to_integer(bytes[n] as int32)); deduce();
  }
  have truncating_remainder(a_rep, 65521) == truncating_remainder((a_seed + adler_byte_sum(bytes, n)), 65521) by { rewrite(truncating_remainder(a_rep, 65521), adler_spec_a(bytes, n, a_seed)); reveal(adler_spec_a(bytes, n, a_seed)); close(); }
  have truncating_remainder(b_rep, 65521) == truncating_remainder((b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)), 65521) by { rewrite(truncating_remainder(b_rep, 65521), adler_spec_b(bytes, n, a_seed, b_seed)); reveal(adler_spec_b(bytes, n, a_seed, b_seed)); close(); }
  apply(adler_representative_delta(a_rep, (a_seed + adler_byte_sum(bytes, n))));
  apply(adler_representative_delta(b_rep, (b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n,
    n))));
  have (b_rep + a_rep + to_integer(bytes[n] as int32)) == (b_seed + to_integer(n + 1) * a_seed
    + adler_weighted_sum(bytes, n + 1, n + 1)) + 65521 * (truncating_quotient(b_rep, 65521)
    - truncating_quotient((b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)), 65521)
    + (truncating_quotient(a_rep, 65521) - truncating_quotient((a_seed + adler_byte_sum(bytes, n)),
    65521))) by {
   rewrite((b_seed + to_integer(n + 1) * a_seed + adler_weighted_sum(bytes, n + 1, n + 1)), (b_seed
     + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)) + (a_seed + adler_byte_sum(bytes, n))
     + to_integer(bytes[n] as int32));
   deduce(
    a_rep == (a_seed + adler_byte_sum(bytes, n)) + 65521 * (truncating_quotient(a_rep, 65521)
      - truncating_quotient((a_seed + adler_byte_sum(bytes, n)), 65521)),
    b_rep == (b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n))
      + 65521 * (truncating_quotient(b_rep, 65521) - truncating_quotient((b_seed + to_integer(n) * a_seed
      + adler_weighted_sum(bytes, n, n)), 65521))
   );
  }
  have 0 <= b_rep + a_rep by deduce(0 <= b_rep, 0 <= a_rep);
  have 0 <= (b_rep + a_rep + to_integer(bytes[n] as int32)) by deduce(0 <= b_rep + a_rep, 0 <= to_integer(bytes[n] as int32));
  have 0 <= (b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)) + (a_seed + adler_byte_sum(bytes, n)) by deduce(0 <= (b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)), 0 <= (a_seed + adler_byte_sum(bytes, n)));
  have 0 <= (b_seed + to_integer(n + 1) * a_seed + adler_weighted_sum(bytes, n + 1, n + 1)) by { rewrite((b_seed + to_integer(n + 1) * a_seed + adler_weighted_sum(bytes, n + 1, n + 1)), (b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)) + (a_seed + adler_byte_sum(bytes, n)) + to_integer(bytes[n] as int32)); deduce(0 <= (b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)) + (a_seed + adler_byte_sum(bytes, n)), 0 <= to_integer(bytes[n] as int32)); }
  apply(adler_residue_congruent((b_rep + a_rep + to_integer(bytes[n] as int32)), (b_seed + to_integer(n + 1) * a_seed + adler_weighted_sum(bytes, n + 1, n + 1)), (truncating_quotient(b_rep, 65521) - truncating_quotient((b_seed + to_integer(n) * a_seed + adler_weighted_sum(bytes, n, n)), 65521) + (truncating_quotient(a_rep, 65521) - truncating_quotient((a_seed + adler_byte_sum(bytes, n)), 65521)))));
  have adler_spec_b(bytes, n + 1, a_seed, b_seed) == truncating_remainder(b_seed + to_integer(n + 1) * a_seed + adler_weighted_sum(bytes, n + 1, n + 1), 65521) by { reveal(adler_spec_b(bytes, n + 1, a_seed, b_seed)); close(); }
  rewrite(adler_spec_b(bytes, n + 1, a_seed, b_seed), truncating_remainder(b_seed + to_integer(n + 1) * a_seed + adler_weighted_sum(bytes, n + 1, n + 1), 65521));
  deduce(truncating_remainder(b_rep + a_rep + to_integer(bytes[n] as int32), 65521) == truncating_remainder(b_seed + to_integer(n + 1) * a_seed + adler_weighted_sum(bytes, n + 1, n + 1), 65521));
 }
}



import click::integer;

// Bounds for the original Adler32::compute lane recombination expressions.
// These conditional arithmetic lemmas do not establish the loop invariants.
// The unchanged Rust source and Charon import are not modified.

theorem adler_recombine_difference(a: uint32) {
    requires a < 65521u32;
    ensures to_integer(65521u32 - a) == 65521 - to_integer(a)
        and 0 <= to_integer(65521u32 - a)
        and to_integer(65521u32 - a) <= 65521
        and to_integer(65521u32 - a) <= to_integer(65521u32) by {
        have a <= 65521u32 by deduce(a < 65521u32);
        have to_integer(65521u32 - a) == to_integer(65521u32) - to_integer(a);
        have 0 <= to_integer(a);
        have to_integer(65521u32 - a) == 65521 - to_integer(a) by deduce(to_integer(65521u32 - a) == to_integer(65521u32) - to_integer(a));
        have 0 <= to_integer(65521u32 - a) by {
            rewrite(to_integer(65521u32 - a), 65521 - to_integer(a));
            deduce(to_integer(a) <= 65521);
        }
        have to_integer(65521u32 - a) <= 65521 by {
            rewrite(to_integer(65521u32 - a), 65521 - to_integer(a));
            deduce(0 <= to_integer(a));
        }
        close();
    }
}

theorem adler_recombine_lane_1(a: uint32, b: uint32) {
    requires a < 65521u32;
    requires to_integer(b) <= 262080;
    ensures to_integer(b + (65521u32 - a)) == to_integer(b) + (65521 - to_integer(a)) * 1
        and to_integer(b + (65521u32 - a)) <= 327601
        and to_integer((b as int64 + (65521u32 - a) as int64)) <= to_integer(4294967295i64) by {
        apply(adler_recombine_difference(a));
        have to_integer(b) + to_integer(65521u32 - a) <= 4294967295 by deduce(to_integer(b) <= 262080, to_integer(65521u32 - a) <= 65521);
        have to_integer(b as int64 + (65521u32 - a) as int64) <= 4294967295;
        have b <= 4294967295u32 - to_integer(65521u32 - a);
        have to_integer(b + (65521u32 - a)) == to_integer(b) + to_integer((65521u32 - a));
        have to_integer(b + (65521u32 - a)) <= 327601 by { rewrite(to_integer(b + (65521u32 - a)), to_integer(b) + to_integer(65521u32 - a)); deduce(to_integer(b) <= 262080, to_integer(65521u32 - a) <= 65521); }
        have to_integer(b + (65521u32 - a)) == to_integer(b) + (65521 - to_integer(a)) * 1 by {
            rewrite(to_integer(b + (65521u32 - a)), to_integer(b) + to_integer(65521u32 - a));
            rewrite(to_integer(65521u32 - a), 65521 - to_integer(a)); deduce();
        }
        close();
    }
}

theorem adler_recombine_lane_2(a: uint32, b: uint32) {
    requires a < 65521u32;
    requires to_integer(b) <= 262080;
    ensures to_integer(b + ((65521u32 - a) * 2u32)) == to_integer(b) + (65521 - to_integer(a)) * 2
        and to_integer(b + ((65521u32 - a) * 2u32)) <= 393122
        and to_integer((b as int64 + ((65521u32 - a) * 2u32) as int64)) <= to_integer(4294967295i64) by {
        apply(adler_recombine_difference(a));
        have to_integer(65521u32 - a) <= to_integer(4294967295u32 / 2u32) by deduce(to_integer(65521u32 - a) <= to_integer(65521u32));
        have 2u32 == 0u32 or to_integer(65521u32 - a) <= to_integer(4294967295u32 / 2u32) by close();
        apply(integer::uint32_multiply_to_integer(65521u32 - a, 2u32));
        have to_integer((65521u32 - a) * 2u32) == (65521 - to_integer(a)) * 2 by {
            rewrite(to_integer((65521u32 - a) * 2u32), to_integer(65521u32 - a) * to_integer(2u32));
            rewrite(to_integer(65521u32 - a), 65521 - to_integer(a)); deduce();
        }
        have to_integer((65521u32 - a) * 2u32) <= 131042 by { rewrite(to_integer((65521u32 - a) * 2u32), to_integer(65521u32 - a) * 2); deduce(to_integer(65521u32 - a) <= 65521); }
        have to_integer(b) + to_integer((65521u32 - a) * 2u32) <= 4294967295 by deduce(to_integer(b) <= 262080, to_integer((65521u32 - a) * 2u32) <= 131042);
        have to_integer(b as int64 + ((65521u32 - a) * 2u32) as int64) <= 4294967295;
        have b <= 4294967295u32 - to_integer((65521u32 - a) * 2u32);
        have to_integer(b + ((65521u32 - a) * 2u32)) == to_integer(b) + to_integer(((65521u32 - a) * 2u32));
        have to_integer(b + ((65521u32 - a) * 2u32)) <= 393122 by { rewrite(to_integer(b + ((65521u32 - a) * 2u32)), to_integer(b) + to_integer((65521u32 - a) * 2u32)); deduce(to_integer(b) <= 262080, to_integer((65521u32 - a) * 2u32) <= 131042); }
        have to_integer(b + ((65521u32 - a) * 2u32)) == to_integer(b) + (65521 - to_integer(a)) * 2 by {
            rewrite(to_integer(b + ((65521u32 - a) * 2u32)), to_integer(b) + to_integer((65521u32 - a) * 2u32));
            rewrite(to_integer((65521u32 - a) * 2u32), (65521 - to_integer(a)) * 2); deduce();
        }
        close();
    }
}

theorem adler_recombine_lane_3(a: uint32, b: uint32) {
    requires a < 65521u32;
    requires to_integer(b) <= 262080;
    ensures to_integer(b + ((65521u32 - a) * 3u32)) == to_integer(b) + (65521 - to_integer(a)) * 3
        and to_integer(b + ((65521u32 - a) * 3u32)) <= 458643
        and to_integer((b as int64 + ((65521u32 - a) * 3u32) as int64)) <= to_integer(4294967295i64) by {
        apply(adler_recombine_difference(a));
        have to_integer(65521u32 - a) <= to_integer(4294967295u32 / 3u32) by deduce(to_integer(65521u32 - a) <= to_integer(65521u32));
        have 3u32 == 0u32 or to_integer(65521u32 - a) <= to_integer(4294967295u32 / 3u32) by close();
        apply(integer::uint32_multiply_to_integer(65521u32 - a, 3u32));
        have to_integer((65521u32 - a) * 3u32) == (65521 - to_integer(a)) * 3 by {
            rewrite(to_integer((65521u32 - a) * 3u32), to_integer(65521u32 - a) * to_integer(3u32));
            rewrite(to_integer(65521u32 - a), 65521 - to_integer(a)); deduce();
        }
        have to_integer((65521u32 - a) * 3u32) <= 196563 by { rewrite(to_integer((65521u32 - a) * 3u32), to_integer(65521u32 - a) * 3); deduce(to_integer(65521u32 - a) <= 65521); }
        have to_integer(b) + to_integer((65521u32 - a) * 3u32) <= 4294967295 by deduce(to_integer(b) <= 262080, to_integer((65521u32 - a) * 3u32) <= 196563);
        have to_integer(b as int64 + ((65521u32 - a) * 3u32) as int64) <= 4294967295;
        have b <= 4294967295u32 - to_integer((65521u32 - a) * 3u32);
        have to_integer(b + ((65521u32 - a) * 3u32)) == to_integer(b) + to_integer(((65521u32 - a) * 3u32));
        have to_integer(b + ((65521u32 - a) * 3u32)) <= 458643 by { rewrite(to_integer(b + ((65521u32 - a) * 3u32)), to_integer(b) + to_integer((65521u32 - a) * 3u32)); deduce(to_integer(b) <= 262080, to_integer((65521u32 - a) * 3u32) <= 196563); }
        have to_integer(b + ((65521u32 - a) * 3u32)) == to_integer(b) + (65521 - to_integer(a)) * 3 by {
            rewrite(to_integer(b + ((65521u32 - a) * 3u32)), to_integer(b) + to_integer((65521u32 - a) * 3u32));
            rewrite(to_integer((65521u32 - a) * 3u32), (65521 - to_integer(a)) * 3); deduce();
        }
        close();
    }
}

// Arithmetic ceilings for the unchanged adler2 deferred-reduction loop.
// These prove bounds on proposed lane invariants and their next additions.
// Establishing and preserving those invariants over the actual iterators is
// a separate obligation; no computed checksum result is assumed here.

function adler_lane_triangle(n: Integer) -> Integer {
    truncating_quotient(n * (n + 1), 2)
}

function adler_lane_a_ceiling(n: Integer) -> Integer { 65520 + 255 * n }
function adler_lane_b_ceiling(n: Integer) -> Integer {
    65520 + 65520 * n + 255 * adler_lane_triangle(n)
}

theorem adler_lane_half_product_5551(n: Integer, divisor: Integer) {
    requires 0 <= n;
    requires n <= 5551;
    requires 2 <= divisor;
    requires divisor <= 2;
    requires divisor != 0;
    ensures truncating_quotient(n * (n + 1), divisor) <= 15409576 by {
        have 1 <= n + 1 by deduce(0 <= n);
        have n + 1 <= 5552 by deduce(n <= 5551);
        have 0 <= n * (n + 1) by {
            deduce(0 <= n, n <= 5551, 1 <= n + 1, n + 1 <= 5552);
        }
        have n * (n + 1) <= 30819152 by {
            deduce(0 <= n, n <= 5551, 1 <= n + 1, n + 1 <= 5552);
        }
        deduce(0 <= n * (n + 1), n * (n + 1) <= 30819152, 2 <= divisor, divisor <= 2);
    }
}

theorem adler_lane_triangle_5551(n: Integer) {
    requires 0 <= n;
    requires n <= 5551;
    ensures adler_lane_triangle(n) <= 15409576 by {
        reveal(adler_lane_triangle(n));
        rewrite(adler_lane_triangle(n), (truncating_quotient((to_integer(n) * (to_integer(n) + 1)), 2) : Integer));
        apply(adler_lane_half_product_5551(n, 2));
    }
}

theorem adler_lane_ceiling_5551(n: Integer) {
    requires 0 <= n;
    requires n <= 5551;
    ensures adler_lane_a_ceiling(n) <= 1481025 by {
        reveal(adler_lane_a_ceiling(n));
        rewrite(adler_lane_a_ceiling(n), ((65520 + (255 * to_integer(n))) : Integer));
        deduce(n <= 5551);
    }
    ensures adler_lane_b_ceiling(n) <= 4293208920 by {
        have adler_lane_triangle(n) <= 15409576 by apply(adler_lane_triangle_5551(n));
        reveal(adler_lane_b_ceiling(n));
        rewrite(adler_lane_b_ceiling(n), ((65520 + (65520 * to_integer(n)) + (255 * adler_lane_triangle(n))) : Integer));
        deduce(n <= 5551, adler_lane_triangle(n) <= 15409576);
    }
}

theorem adler_lane_half_product_5552(n: Integer, divisor: Integer) {
    requires 0 <= n;
    requires n <= 5552;
    requires 2 <= divisor;
    requires divisor <= 2;
    requires divisor != 0;
    ensures truncating_quotient(n * (n + 1), divisor) <= 15415128 by {
        have 1 <= n + 1 by deduce(0 <= n);
        have n + 1 <= 5553 by deduce(n <= 5552);
        have 0 <= n * (n + 1) by {
            deduce(0 <= n, n <= 5552, 1 <= n + 1, n + 1 <= 5553);
        }
        have n * (n + 1) <= 30830256 by {
            deduce(0 <= n, n <= 5552, 1 <= n + 1, n + 1 <= 5553);
        }
        deduce(0 <= n * (n + 1), n * (n + 1) <= 30830256, 2 <= divisor, divisor <= 2);
    }
}

theorem adler_lane_triangle_5552(n: Integer) {
    requires 0 <= n;
    requires n <= 5552;
    ensures adler_lane_triangle(n) <= 15415128 by {
        reveal(adler_lane_triangle(n));
        rewrite(adler_lane_triangle(n), (truncating_quotient((to_integer(n) * (to_integer(n) + 1)), 2) : Integer));
        apply(adler_lane_half_product_5552(n, 2));
    }
}

theorem adler_lane_ceiling_5552(n: Integer) {
    requires 0 <= n;
    requires n <= 5552;
    ensures adler_lane_a_ceiling(n) <= 1481280 by {
        reveal(adler_lane_a_ceiling(n));
        rewrite(adler_lane_a_ceiling(n), ((65520 + (255 * to_integer(n))) : Integer));
        deduce(n <= 5552);
    }
    ensures adler_lane_b_ceiling(n) <= 4294690200 by {
        have adler_lane_triangle(n) <= 15415128 by apply(adler_lane_triangle_5552(n));
        reveal(adler_lane_b_ceiling(n));
        rewrite(adler_lane_b_ceiling(n), ((65520 + (65520 * to_integer(n)) + (255 * adler_lane_triangle(n))) : Integer));
        deduce(n <= 5552, adler_lane_triangle(n) <= 15415128);
    }
}

theorem adler_lane_initial_ceiling() {
    ensures adler_lane_a_ceiling(0) == 65520 by {
        reveal(adler_lane_a_ceiling(0));
        rewrite(adler_lane_a_ceiling(0), ((65520 + (255 * to_integer(0))) : Integer)); close();
    }
    ensures adler_lane_b_ceiling(0) == 65520 by {
        reveal(adler_lane_b_ceiling(0));
        rewrite(adler_lane_b_ceiling(0), ((65520 + (65520 * to_integer(0)) + (255 * adler_lane_triangle(0))) : Integer));
        reveal(adler_lane_triangle(0));
        rewrite(adler_lane_triangle(0), (truncating_quotient((to_integer(0) * (to_integer(0) + 1)), 2) : Integer)); close();
    }
}

theorem adler_lane_step_a(n: Integer, a: Integer, byte: Integer) {
    requires 0 <= n;
    requires n < 5552;
    requires 0 <= a;
    requires a <= adler_lane_a_ceiling(n);
    requires 0 <= byte;
    requires byte <= 255;
    ensures 0 <= a + byte by deduce(0 <= a, 0 <= byte);
    ensures a + byte <= 1481280 by {
        have n <= 5551 by deduce(n < 5552);
        have adler_lane_a_ceiling(n) <= 1481025 by apply(adler_lane_ceiling_5551(n));
        deduce(a <= adler_lane_a_ceiling(n), adler_lane_a_ceiling(n) <= 1481025, byte <= 255);
    }
}

theorem adler_lane_step_b(n: Integer, a: Integer, b: Integer, byte: Integer) {
    requires 0 <= n;
    requires n < 5552;
    requires 0 <= a;
    requires a <= adler_lane_a_ceiling(n);
    requires 0 <= b;
    requires b <= adler_lane_b_ceiling(n);
    requires 0 <= byte;
    requires byte <= 255;
    ensures 0 <= b + (a + byte) by { deduce(0 <= b, 0 <= a, 0 <= byte); }
    ensures b + (a + byte) <= 4294690200 by {
        have n <= 5551 by deduce(n < 5552);
        have adler_lane_b_ceiling(n) <= 4293208920 by apply(adler_lane_ceiling_5551(n));
        have a + byte <= 1481280 by apply(adler_lane_step_a(n, a, byte));
        deduce(b <= adler_lane_b_ceiling(n), adler_lane_b_ceiling(n) <= 4293208920, a + byte <= 1481280);
    }
}

theorem adler_lane_limit_is_tight() {
    ensures adler_lane_b_ceiling(5552) == 4294690200 by {
        reveal(adler_lane_b_ceiling(5552));
        rewrite(adler_lane_b_ceiling(5552), ((65520 + (65520 * to_integer(5552)) + (255 * adler_lane_triangle(5552))) : Integer)); reveal(adler_lane_triangle(5552)); rewrite(adler_lane_triangle(5552), (truncating_quotient((to_integer(5552) * (to_integer(5552) + 1)), 2) : Integer)); close();
    }
    ensures adler_lane_b_ceiling(5552) <= 4294967295 by {
        reveal(adler_lane_b_ceiling(5552));
        rewrite(adler_lane_b_ceiling(5552), ((65520 + (65520 * to_integer(5552)) + (255 * adler_lane_triangle(5552))) : Integer)); reveal(adler_lane_triangle(5552)); rewrite(adler_lane_triangle(5552), (truncating_quotient((to_integer(5552) * (to_integer(5552) + 1)), 2) : Integer)); close();
    }
    ensures adler_lane_b_ceiling(5553) == 4296171735 by {
        reveal(adler_lane_b_ceiling(5553));
        rewrite(adler_lane_b_ceiling(5553), ((65520 + (65520 * to_integer(5553)) + (255 * adler_lane_triangle(5553))) : Integer)); reveal(adler_lane_triangle(5553)); rewrite(adler_lane_triangle(5553), (truncating_quotient((to_integer(5553) * (to_integer(5553) + 1)), 2) : Integer)); close();
    }
    ensures adler_lane_b_ceiling(5553) > 4294967295 by {
        reveal(adler_lane_b_ceiling(5553));
        rewrite(adler_lane_b_ceiling(5553), ((65520 + (65520 * to_integer(5553)) + (255 * adler_lane_triangle(5553))) : Integer)); reveal(adler_lane_triangle(5553)); rewrite(adler_lane_triangle(5553), (truncating_quotient((to_integer(5553) * (to_integer(5553) + 1)), 2) : Integer)); close();
    }
}
theorem adler_lane_a_invariant_step(n: Integer, a: Integer, byte: Integer) {
    requires a <= adler_lane_a_ceiling(n);
    requires byte <= 255;
    ensures a + byte <= adler_lane_a_ceiling(n + 1) by {
        reveal(adler_lane_a_ceiling(n));
        have a <= 65520 + 255 * n by {
            rewrite(65520 + 255 * n, adler_lane_a_ceiling(n));
            close();
        }
        have a + byte <= (65520 + 255 * n) + 255 by {
            apply(click::integer::add_le(a, 65520 + 255 * n, byte, 255));
        }
        have 255 * (n + 1) == 255 * n + 255 * 1 by {
            apply(click::integer::multiply_add_left(n, 1, 255));
        }
        reveal(adler_lane_a_ceiling(n + 1));
        rewrite(adler_lane_a_ceiling(n + 1), ((65520 + (255 * to_integer((n + 1)))) : Integer));
        rewrite(255 * (n + 1), 255 * n + 255 * 1);
        deduce(a + byte <= (65520 + 255 * n) + 255);
    }
}

theorem adler_lane_triangle_successor(n: Integer) {
    requires 0 <= n;
    requires n <= 5551;
    ensures adler_lane_triangle(n + 1) == adler_lane_triangle(n) + (n + 1) by {
        have 1 <= n + 1 by deduce(0 <= n);
        have n + 1 <= 5552 by deduce(n <= 5551);
        have 0 <= n + 1 by deduce(0 <= n);
        have 0 <= n * (n + 1) by {
            deduce(0 <= n, n <= 5551, 1 <= n + 1, n + 1 <= 5552);
        }
        have (n + 1) * ((n + 1) + 1) == n * (n + 1) + 2 * (n + 1) by {
            deduce();
        }
        reveal(adler_lane_triangle(n + 1));
        rewrite(adler_lane_triangle(n + 1), (truncating_quotient((to_integer((n + 1)) * (to_integer((n + 1)) + 1)), 2) : Integer));
        reveal(adler_lane_triangle(n));
        rewrite(adler_lane_triangle(n), (truncating_quotient((to_integer(n) * (to_integer(n) + 1)), 2) : Integer));
        rewrite((n + 1) * ((n + 1) + 1), n * (n + 1) + 2 * (n + 1));
        deduce(0 <= n * (n + 1), 0 <= n + 1);
    }
}

theorem adler_lane_b_ceiling_successor(n: Integer) {
    requires 0 <= n;
    requires n <= 5551;
    ensures adler_lane_b_ceiling(n + 1) == adler_lane_b_ceiling(n) + adler_lane_a_ceiling(n + 1) by {
        have adler_lane_triangle(n + 1) == adler_lane_triangle(n) + (n + 1) by apply(adler_lane_triangle_successor(n));
        reveal(adler_lane_b_ceiling(n + 1));
        rewrite(adler_lane_b_ceiling(n + 1), ((65520 + (65520 * to_integer((n + 1))) + (255 * adler_lane_triangle((n + 1)))) : Integer));
        reveal(adler_lane_b_ceiling(n));
        rewrite(adler_lane_b_ceiling(n), ((65520 + (65520 * to_integer(n)) + (255 * adler_lane_triangle(n))) : Integer));
        reveal(adler_lane_a_ceiling(n + 1));
        rewrite(adler_lane_a_ceiling(n + 1), ((65520 + (255 * to_integer((n + 1)))) : Integer));
        have 65520 * (n + 1) == 65520 * n + 65520 * 1 by {
            apply(click::integer::multiply_add_left(n, 1, 65520));
        }
        have 255 * (adler_lane_triangle(n) + (n + 1)) ==
            255 * adler_lane_triangle(n) + 255 * (n + 1) by {
            apply(click::integer::multiply_add_left(adler_lane_triangle(n), n + 1, 255));
        }
        rewrite(adler_lane_triangle(n + 1), adler_lane_triangle(n) + (n + 1));
        rewrite(65520 * (n + 1), 65520 * n + 65520 * 1);
        rewrite(255 * (adler_lane_triangle(n) + (n + 1)), 255 * adler_lane_triangle(n) + 255 * (n + 1));
        deduce();
    }
}

theorem adler_lane_b_invariant_step(n: Integer, a: Integer, b: Integer, byte: Integer) {
    requires 0 <= n;
    requires n < 5552;
    requires a <= adler_lane_a_ceiling(n);
    requires b <= adler_lane_b_ceiling(n);
    requires byte <= 255;
    ensures b + (a + byte) <= adler_lane_b_ceiling(n + 1) by {
        have n <= 5551 by deduce(n < 5552);
        have a + byte <= adler_lane_a_ceiling(n + 1) by apply(adler_lane_a_invariant_step(n, a, byte));
        have adler_lane_b_ceiling(n + 1) == adler_lane_b_ceiling(n) + adler_lane_a_ceiling(n + 1) by apply(adler_lane_b_ceiling_successor(n));
        rewrite(adler_lane_b_ceiling(n + 1), adler_lane_b_ceiling(n) + adler_lane_a_ceiling(n + 1));
        apply(click::integer::add_le(b, adler_lane_b_ceiling(n), a + byte, adler_lane_a_ceiling(n + 1)));
    }
}

// These implications now reach the actual widened guard in U32X4::add_assign.
theorem adler_lane_native_a_sum_fits(n: Integer, a: uint32, byte: uint32) {
    requires 0 <= n;
    requires n < 5552;
    requires 0 <= to_integer(a);
    requires to_integer(a) <= adler_lane_a_ceiling(n);
    requires 0 <= to_integer(byte);
    requires to_integer(byte) <= 255;
    ensures to_integer(a) + to_integer(byte) <= 4294967295 by {
        have to_integer(a) + to_integer(byte) <= 1481280 by apply(adler_lane_step_a(n, to_integer(a), to_integer(byte)));
        deduce(to_integer(a) + to_integer(byte) <= 1481280);
    }
}

theorem adler_lane_native_a_step(n: Integer, a: uint32, byte: uint32) {
    requires 0 <= n;
    requires n < 5552;
    requires 0 <= to_integer(a);
    requires to_integer(a) <= adler_lane_a_ceiling(n);
    requires 0 <= to_integer(byte);
    requires to_integer(byte) <= 255;
    ensures to_integer((a as int64 + byte as int64)) <= to_integer(4294967295i64) by {
        have to_integer(a) + to_integer(byte) <= 4294967295 by apply(adler_lane_native_a_sum_fits(n, a, byte));
        have to_integer(a as int64 + byte as int64) <= 4294967295;
        close();
    }
    ensures to_integer(a + byte) == to_integer(a) + to_integer(byte) by {
        have to_integer(a) + to_integer(byte) <= 4294967295 by apply(adler_lane_native_a_sum_fits(n, a, byte));
        have to_integer(a + byte) == to_integer(a) + to_integer(byte);
        close();
    }
    ensures to_integer(a + byte) <= adler_lane_a_ceiling(n + 1) by {
        have to_integer(a) + to_integer(byte) <= 4294967295 by apply(adler_lane_native_a_sum_fits(n, a, byte));
        have to_integer(a + byte) == to_integer(a) + to_integer(byte);
        rewrite(to_integer(a + byte), to_integer(a) + to_integer(byte));
        apply(adler_lane_a_invariant_step(n, to_integer(a), to_integer(byte)));
    }
}

theorem adler_lane_native_b_sum_fits(n: Integer, a: uint32, b: uint32, byte: uint32) {
    requires 0 <= n;
    requires n < 5552;
    requires 0 <= to_integer(a);
    requires to_integer(a) <= adler_lane_a_ceiling(n);
    requires 0 <= to_integer(b);
    requires to_integer(b) <= adler_lane_b_ceiling(n);
    requires 0 <= to_integer(byte);
    requires to_integer(byte) <= 255;
    ensures to_integer(b) + to_integer(a + byte) <= 4294967295 by {
        have to_integer(a + byte) == to_integer(a) + to_integer(byte) by apply(adler_lane_native_a_step(n, a, byte));
        have to_integer(b) + (to_integer(a) + to_integer(byte)) <= 4294690200 by apply(adler_lane_step_b(n, to_integer(a), to_integer(b), to_integer(byte)));
        deduce(
            to_integer(b) + (to_integer(a) + to_integer(byte)) <= 4294690200,
            to_integer(a + byte) == to_integer(a) + to_integer(byte)
        );
    }
}

theorem adler_lane_native_b_step(n: Integer, a: uint32, b: uint32, byte: uint32) {
    requires 0 <= n;
    requires n < 5552;
    requires 0 <= to_integer(a);
    requires to_integer(a) <= adler_lane_a_ceiling(n);
    requires 0 <= to_integer(b);
    requires to_integer(b) <= adler_lane_b_ceiling(n);
    requires 0 <= to_integer(byte);
    requires to_integer(byte) <= 255;
    ensures to_integer((b as int64 + (a + byte) as int64)) <= to_integer(4294967295i64) by {
        have to_integer(b) + to_integer(a + byte) <= 4294967295 by apply(adler_lane_native_b_sum_fits(n, a, b, byte));
        have to_integer(b as int64 + (a + byte) as int64) <= 4294967295;
        close();
    }
    ensures to_integer(b + (a + byte)) == to_integer(b) + to_integer(a + byte) by {
        have to_integer(b) + to_integer(a + byte) <= 4294967295 by apply(adler_lane_native_b_sum_fits(n, a, b, byte));
        apply(click::integer::uint32_add_to_integer(b, a + byte));
        close();
    }
    ensures to_integer(b + (a + byte)) <= adler_lane_b_ceiling(n + 1) by {
        have to_integer(b) + to_integer(a + byte) <= 4294967295 by apply(adler_lane_native_b_sum_fits(n, a, b, byte));
        apply(click::integer::uint32_add_to_integer(b, a + byte));
        have to_integer(a + byte) == to_integer(a) + to_integer(byte) by apply(adler_lane_native_a_step(n, a, byte));
        rewrite(to_integer(b + (a + byte)), to_integer(b) + to_integer(a + byte));
        rewrite(to_integer(a + byte), to_integer(a) + to_integer(byte));
        apply(adler_lane_b_invariant_step(n, to_integer(a), to_integer(b), to_integer(byte)));
    }
}

import click::integer;

// The vector index is a logical observation of existing remaining-byte state.
// No runtime counter is added, and no loop invariant is assumed established.
function adler_lane_vectors_consumed(total: int32, remaining: int32) -> Integer {
    truncating_quotient(to_integer(total) - to_integer(remaining), 4)
}

theorem adler_lane_iterator_observations(total: int32, remaining: int32) {
    requires 0 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    ensures 0 <= to_integer(remaining);
    ensures to_integer(remaining) <= to_integer(total);
    ensures to_integer(total) <= 22208;
}

theorem adler_lane_iterator_consumed_bounds(total: int32, remaining: int32) {
    requires 0 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    ensures 0 <= to_integer(total) - to_integer(remaining) by {
        have to_integer(remaining) <= to_integer(total) by apply(adler_lane_iterator_observations(total, remaining));
        deduce(to_integer(remaining) <= to_integer(total));
    }
    ensures to_integer(total) - to_integer(remaining) <= 22208 by {
        have 0 <= to_integer(remaining) by apply(adler_lane_iterator_observations(total, remaining));
        have to_integer(total) <= 22208 by apply(adler_lane_iterator_observations(total, remaining));
        deduce(0 <= to_integer(remaining), to_integer(total) <= 22208);
    }
}

theorem adler_lane_iterator_count_bounds(consumed: Integer, divisor: Integer) {
    requires 0 <= consumed;
    requires consumed <= 22208;
    requires 4 <= divisor;
    requires divisor <= 4;
    requires divisor != 0;
    ensures 0 <= truncating_quotient(consumed, divisor) by {
        deduce(0 <= consumed, consumed <= 22208, 4 <= divisor, divisor <= 4);
    }
    ensures truncating_quotient(consumed, divisor) <= 5552 by {
        deduce(0 <= consumed, consumed <= 22208, 4 <= divisor, divisor <= 4);
    }
}

theorem adler_lane_iterator_index_bounds(total: int32, remaining: int32) {
    requires 0 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    ensures 0 <= adler_lane_vectors_consumed(total, remaining) by {
        have 0 <= to_integer(total) - to_integer(remaining) by apply(adler_lane_iterator_consumed_bounds(total, remaining));
        have to_integer(total) - to_integer(remaining) <= 22208 by apply(adler_lane_iterator_consumed_bounds(total, remaining));
        reveal(adler_lane_vectors_consumed(total, remaining));
        rewrite(adler_lane_vectors_consumed(total, remaining), (truncating_quotient((to_integer(total) - to_integer(remaining)), 4) : Integer));
        apply(adler_lane_iterator_count_bounds(to_integer(total) - to_integer(remaining), 4));
    }
    ensures adler_lane_vectors_consumed(total, remaining) <= 5552 by {
        have 0 <= to_integer(total) - to_integer(remaining) by apply(adler_lane_iterator_consumed_bounds(total, remaining));
        have to_integer(total) - to_integer(remaining) <= 22208 by apply(adler_lane_iterator_consumed_bounds(total, remaining));
        reveal(adler_lane_vectors_consumed(total, remaining));
        rewrite(adler_lane_vectors_consumed(total, remaining), (truncating_quotient((to_integer(total) - to_integer(remaining)), 4) : Integer));
        apply(adler_lane_iterator_count_bounds(to_integer(total) - to_integer(remaining), 4));
    }
}

theorem adler_lane_iterator_initial(total: int32) {
    ensures adler_lane_vectors_consumed(total, total) == 0 by {
        have to_integer(total) - to_integer(total) == 0 by deduce();
        reveal(adler_lane_vectors_consumed(total, total));
        rewrite(adler_lane_vectors_consumed(total, total), (truncating_quotient((to_integer(total) - to_integer(total)), 4) : Integer));
        rewrite(to_integer(total) - to_integer(total), 0); close();
    }
}

theorem adler_lane_iterator_next_defined(total: int32, remaining: int32) {
    requires 4 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    ensures defined(remaining - 4) by {
        have remaining <= 22208 by deduce(remaining <= total, total <= 22208);
        deduce(4 <= remaining, remaining <= 22208);
    }
}

theorem adler_lane_iterator_count_before_next(consumed: Integer, divisor: Integer) {
    requires 0 <= consumed;
    requires consumed <= 22204;
    requires 4 <= divisor;
    requires divisor <= 4;
    requires divisor != 0;
    ensures truncating_quotient(consumed, divisor) <= 5551 by {
        deduce(0 <= consumed, consumed <= 22204, 4 <= divisor, divisor <= 4);
    }
}

theorem adler_lane_iterator_index_before_next(total: int32, remaining: int32) {
    requires 0 <= remaining;
    requires 4 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    ensures adler_lane_vectors_consumed(total, remaining) <= 5551 by {
        have 0 <= to_integer(total) - to_integer(remaining) by apply(adler_lane_iterator_consumed_bounds(total, remaining));
        have 4 <= to_integer(remaining);
        have to_integer(total) <= 22208 by apply(adler_lane_iterator_observations(total, remaining));
        have to_integer(total) - to_integer(remaining) <= 22204 by deduce(4 <= to_integer(remaining), to_integer(total) <= 22208);
        reveal(adler_lane_vectors_consumed(total, remaining));
        rewrite(adler_lane_vectors_consumed(total, remaining), (truncating_quotient((to_integer(total) - to_integer(remaining)), 4) : Integer));
        apply(adler_lane_iterator_count_before_next(to_integer(total) - to_integer(remaining), 4));
    }
}

theorem adler_lane_iterator_quotient_shift(consumed: Integer, increment: Integer) {
    requires 0 <= consumed;
    requires 0 <= increment;
    ensures truncating_quotient(consumed + 4 * increment, 4) == truncating_quotient(consumed, 4) + increment by {
        deduce(0 <= consumed, 0 <= increment);
    }
}

theorem adler_lane_iterator_successor(total: int32, remaining: int32) {
    requires 0 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    requires defined(remaining - 4);
    ensures adler_lane_vectors_consumed(total, remaining - 4) == adler_lane_vectors_consumed(total, remaining) + 1 by {
        have to_integer(remaining - 4) == to_integer(remaining) - 4;
        have 0 <= to_integer(total) - to_integer(remaining) by apply(adler_lane_iterator_consumed_bounds(total, remaining));
        have to_integer(total) - (to_integer(remaining) - 4) == (to_integer(total) - to_integer(remaining)) + 4 * 1 by deduce();
        reveal(adler_lane_vectors_consumed(total, remaining - 4));
        rewrite(adler_lane_vectors_consumed(total, remaining - 4), (truncating_quotient((to_integer(total) - to_integer(((remaining - 4) as int32))), 4) : Integer));
        reveal(adler_lane_vectors_consumed(total, remaining));
        rewrite(adler_lane_vectors_consumed(total, remaining), (truncating_quotient((to_integer(total) - to_integer(remaining)), 4) : Integer));
        rewrite(to_integer(remaining - 4), to_integer(remaining) - 4);
        rewrite(to_integer(total) - (to_integer(remaining) - 4), (to_integer(total) - to_integer(remaining)) + 4 * 1);
        apply(adler_lane_iterator_quotient_shift(to_integer(total) - to_integer(remaining), 1));
        deduce(
            truncating_quotient((to_integer(total) - to_integer(remaining)) + 4 * 1, 4)
                == truncating_quotient(to_integer(total) - to_integer(remaining), 4) + 1
        );
    }
}

// Compose the native lane updates with the index observed at the iterator head.
theorem adler_lane_iterator_native_step(total: int32, remaining: int32, a: uint32, b: uint32, byte: uint32) {
    requires 0 <= remaining;
    requires 4 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    requires 0 <= to_integer(a);
    requires to_integer(a) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining));
    requires 0 <= to_integer(b);
    requires to_integer(b) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining));
    requires 0 <= to_integer(byte);
    requires to_integer(byte) <= 255;
    ensures to_integer((a as int64 + byte as int64)) <= to_integer(4294967295i64) by {
        have 0 <= adler_lane_vectors_consumed(total, remaining) by apply(adler_lane_iterator_index_bounds(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) <= 5551 by apply(adler_lane_iterator_index_before_next(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) < 5552 by deduce(adler_lane_vectors_consumed(total, remaining) <= 5551);
        apply(adler_lane_native_a_step(adler_lane_vectors_consumed(total, remaining), a, byte));
    }
    ensures to_integer((b as int64 + (a + byte) as int64)) <= to_integer(4294967295i64) by {
        have 0 <= adler_lane_vectors_consumed(total, remaining) by apply(adler_lane_iterator_index_bounds(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) <= 5551 by apply(adler_lane_iterator_index_before_next(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) < 5552 by deduce(adler_lane_vectors_consumed(total, remaining) <= 5551);
        apply(adler_lane_native_b_step(adler_lane_vectors_consumed(total, remaining), a, b, byte));
    }
    ensures to_integer(a + byte) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining) + 1) by {
        have 0 <= adler_lane_vectors_consumed(total, remaining) by apply(adler_lane_iterator_index_bounds(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) <= 5551 by apply(adler_lane_iterator_index_before_next(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) < 5552 by deduce(adler_lane_vectors_consumed(total, remaining) <= 5551);
        apply(adler_lane_native_a_step(adler_lane_vectors_consumed(total, remaining), a, byte));
    }
    ensures to_integer(b + (a + byte)) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining) + 1) by {
        have 0 <= adler_lane_vectors_consumed(total, remaining) by apply(adler_lane_iterator_index_bounds(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) <= 5551 by apply(adler_lane_iterator_index_before_next(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) < 5552 by deduce(adler_lane_vectors_consumed(total, remaining) <= 5551);
        apply(adler_lane_native_b_step(adler_lane_vectors_consumed(total, remaining), a, b, byte));
    }
}

theorem adler_lane_iterator_successor_ceilings(total: int32, remaining: int32) {
    requires 0 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    requires defined(remaining - 4);
    ensures adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining - 4)) == adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining) + 1) by {
        have adler_lane_vectors_consumed(total, remaining - 4) == adler_lane_vectors_consumed(total, remaining) + 1 by apply(adler_lane_iterator_successor(total, remaining));
        reveal(adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining - 4)));
        rewrite(adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining - 4)), ((65520 + (255 * to_integer(adler_lane_vectors_consumed(total, (remaining - 4))))) : Integer));
        reveal(adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining) + 1));
        rewrite(adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining) + 1), ((65520 + (255 * to_integer((adler_lane_vectors_consumed(total, remaining) + 1)))) : Integer));
        rewrite(adler_lane_vectors_consumed(total, remaining - 4), adler_lane_vectors_consumed(total, remaining) + 1); close();
    }
    ensures adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining - 4)) == adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining) + 1) by {
        have adler_lane_vectors_consumed(total, remaining - 4) == adler_lane_vectors_consumed(total, remaining) + 1 by apply(adler_lane_iterator_successor(total, remaining));
        reveal(adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining - 4)));
        rewrite(adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining - 4)), ((65520 + (65520 * to_integer(adler_lane_vectors_consumed(total, (remaining - 4)))) + (255 * adler_lane_triangle(adler_lane_vectors_consumed(total, (remaining - 4))))) : Integer));
        reveal(adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining) + 1));
        rewrite(adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining) + 1), ((65520 + (65520 * to_integer((adler_lane_vectors_consumed(total, remaining) + 1))) + (255 * adler_lane_triangle((adler_lane_vectors_consumed(total, remaining) + 1)))) : Integer));
        reveal(adler_lane_triangle(adler_lane_vectors_consumed(total, remaining - 4)));
        rewrite(adler_lane_triangle(adler_lane_vectors_consumed(total, remaining - 4)), (truncating_quotient((to_integer(adler_lane_vectors_consumed(total, (remaining - 4))) * (to_integer(adler_lane_vectors_consumed(total, (remaining - 4))) + 1)), 2) : Integer));
        reveal(adler_lane_triangle(adler_lane_vectors_consumed(total, remaining) + 1));
        rewrite(adler_lane_triangle(adler_lane_vectors_consumed(total, remaining) + 1), (truncating_quotient((to_integer((adler_lane_vectors_consumed(total, remaining) + 1)) * (to_integer((adler_lane_vectors_consumed(total, remaining) + 1)) + 1)), 2) : Integer));
        rewrite(adler_lane_vectors_consumed(total, remaining - 4), adler_lane_vectors_consumed(total, remaining) + 1); close();
    }
}

theorem adler_lane_iterator_native_preservation(total: int32, remaining: int32, a: uint32, b: uint32, byte: uint32) {
    requires 0 <= remaining;
    requires 4 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    requires 0 <= to_integer(a);
    requires to_integer(a) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining));
    requires 0 <= to_integer(b);
    requires to_integer(b) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining));
    requires 0 <= to_integer(byte);
    requires to_integer(byte) <= 255;
    ensures to_integer(a + byte) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining - 4)) by {
        have to_integer(a + byte) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining) + 1) by apply(adler_lane_iterator_native_step(total, remaining, a, b, byte));
        have defined(remaining - 4) by apply(adler_lane_iterator_next_defined(total, remaining));
        have adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining - 4)) == adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining) + 1) by apply(adler_lane_iterator_successor_ceilings(total, remaining));
        rewrite(adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining - 4)), adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining) + 1)); close();
    }
    ensures to_integer(b + (a + byte)) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining - 4)) by {
        have to_integer(b + (a + byte)) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining) + 1) by apply(adler_lane_iterator_native_step(total, remaining, a, b, byte));
        have defined(remaining - 4) by apply(adler_lane_iterator_next_defined(total, remaining));
        have adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining - 4)) == adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining) + 1) by apply(adler_lane_iterator_successor_ceilings(total, remaining));
        rewrite(adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining - 4)), adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining) + 1)); close();
    }
}

theorem adler_lane_iterator_boundaries() {
    ensures adler_lane_vectors_consumed(0, 0) == 0 by { reveal(adler_lane_vectors_consumed(0, 0)); rewrite(adler_lane_vectors_consumed(0, 0), (truncating_quotient((to_integer(0) - to_integer(0)), 4) : Integer)); close(); }
    ensures adler_lane_vectors_consumed(3, 0) == 0 by { reveal(adler_lane_vectors_consumed(3, 0)); rewrite(adler_lane_vectors_consumed(3, 0), (truncating_quotient((to_integer(3) - to_integer(0)), 4) : Integer)); close(); }
    ensures adler_lane_vectors_consumed(4, 0) == 1 by { reveal(adler_lane_vectors_consumed(4, 0)); rewrite(adler_lane_vectors_consumed(4, 0), (truncating_quotient((to_integer(4) - to_integer(0)), 4) : Integer)); close(); }
    ensures adler_lane_vectors_consumed(8, 4) == 1 by { reveal(adler_lane_vectors_consumed(8, 4)); rewrite(adler_lane_vectors_consumed(8, 4), (truncating_quotient((to_integer(8) - to_integer(4)), 4) : Integer)); close(); }
    ensures adler_lane_vectors_consumed(22204, 0) == 5551 by { reveal(adler_lane_vectors_consumed(22204, 0)); rewrite(adler_lane_vectors_consumed(22204, 0), (truncating_quotient((to_integer(22204) - to_integer(0)), 4) : Integer)); close(); }
    ensures adler_lane_vectors_consumed(22208, 4) == 5551 by { reveal(adler_lane_vectors_consumed(22208, 4)); rewrite(adler_lane_vectors_consumed(22208, 4), (truncating_quotient((to_integer(22208) - to_integer(4)), 4) : Integer)); close(); }
    ensures adler_lane_vectors_consumed(22208, 0) == 5552 by { reveal(adler_lane_vectors_consumed(22208, 0)); rewrite(adler_lane_vectors_consumed(22208, 0), (truncating_quotient((to_integer(22208) - to_integer(0)), 4) : Integer)); close(); }
}

// Initialization after construction or MOD reduction uses only the real lengths.
theorem adler_lane_iterator_reduced_initial(total: int32, a: uint32, b: uint32) {
    requires to_integer(a) <= 65520;
    requires to_integer(b) <= 65520;
    ensures to_integer(a) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(total, total)) by {
        apply(adler_lane_iterator_initial(total));
        apply(adler_lane_initial_ceiling());
        rewrite(adler_lane_vectors_consumed(total, total), 0);
        rewrite(adler_lane_a_ceiling(0), 65520); close();
    }
    ensures to_integer(b) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(total, total)) by {
        apply(adler_lane_iterator_initial(total));
        apply(adler_lane_initial_ceiling());
        rewrite(adler_lane_vectors_consumed(total, total), 0);
        rewrite(adler_lane_b_ceiling(0), 65520); close();
    }
}

// Match both Integer-sum preconditions of the unchanged AddAssign helper.
theorem adler_lane_iterator_add_contracts(total: int32, remaining: int32, a: uint32, b: uint32, byte: uint32) {
    requires 0 <= remaining;
    requires 4 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    requires 0 <= to_integer(a);
    requires to_integer(a) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining));
    requires 0 <= to_integer(b);
    requires to_integer(b) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining));
    requires 0 <= to_integer(byte);
    requires to_integer(byte) <= 255;
    ensures to_integer(a) + to_integer(byte) <= 4294967295 by {
        have 0 <= adler_lane_vectors_consumed(total, remaining) by apply(adler_lane_iterator_index_bounds(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) <= 5551 by apply(adler_lane_iterator_index_before_next(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) < 5552 by deduce(adler_lane_vectors_consumed(total, remaining) <= 5551);
        apply(adler_lane_native_a_sum_fits(adler_lane_vectors_consumed(total, remaining), a, byte));
    }
    ensures to_integer(b) + to_integer(a + byte) <= 4294967295 by {
        have 0 <= adler_lane_vectors_consumed(total, remaining) by apply(adler_lane_iterator_index_bounds(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) <= 5551 by apply(adler_lane_iterator_index_before_next(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) < 5552 by deduce(adler_lane_vectors_consumed(total, remaining) <= 5551);
        apply(adler_lane_native_b_sum_fits(adler_lane_vectors_consumed(total, remaining), a, b, byte));
    }
}

import click::integer;

theorem adler_small_quotient_bounds(n: Integer, d: Integer) {
 requires 0 <= n;
 requires n <= 22207;
 requires 4 <= d;
 requires d != 0;
 ensures 0 <= truncating_quotient(n, d) by {
  have 1 <= d by deduce(4 <= d);
  have 0 * d <= n by deduce(0 <= n);
  apply(integer::positive_divisor_quotient_lower(n, d, 0));
 }
 ensures truncating_quotient(n, d) <= 5551 by {
  have 1 <= d by deduce(4 <= d);
  have n < 5552 * d by deduce(n <= 22207, 4 <= d);
  apply(integer::positive_divisor_quotient_strict_upper(n, d, 5552));
  deduce(truncating_quotient(n, d) < 5552);
 }
}
function adler_vector_prefix(n: Integer) -> Integer {
 n - truncating_remainder(n, 4)
}
theorem adler_small_partition(n: Integer) {
 requires 0 <= n;
 requires n <= 22207;
 ensures 0 <= adler_vector_prefix(n) and adler_vector_prefix(n) <= 22204 by {
  apply(integer::truncation_identity(n, 4));
  apply(adler_small_quotient_bounds(n, 4));
  reveal(adler_vector_prefix(n));
  rewrite(adler_vector_prefix(n), ((to_integer(n) - truncating_remainder(n, 4)) : Integer));
  all {
      0 <= ((to_integer(n) - truncating_remainder(n, 4)) : Integer) => {
          deduce(n == truncating_quotient(n, 4) * 4 + truncating_remainder(n, 4), 0 <= truncating_quotient(n, 4));
      }
      ((to_integer(n) - truncating_remainder(n, 4)) : Integer) <= 22204 => {
          deduce(n == truncating_quotient(n, 4) * 4 + truncating_remainder(n, 4), truncating_quotient(n, 4) <= 5551);
      }
  }
 }
 ensures 0 <= truncating_remainder(n, 4) by apply(integer::nonnegative_dividend_remainder(n, 4));
 ensures truncating_remainder(n, 4) <= 3 by {
  apply(integer::positive_divisor_remainder_upper(n, 4));
  have truncating_remainder(n, 4) <= 3 by { deduce(truncating_remainder(n, 4) <= 4 - 1); }
  deduce(truncating_remainder(n, 4) <= 4 - 1);
 }
}

theorem adler_unsigned_small_partition(n: uint64) {
 requires n <= 22207u64;
 ensures 0 <= to_integer(n - n % 4u64) and to_integer(n - n % 4u64) <= 22204 by {
  have 0u64 <= n by close();
  apply(adler_small_partition(to_integer(n)));
  have to_integer(4u64) != 0 by { close(); }
  apply(integer::uint64_remainder_to_integer(n, 4u64));
  have to_integer(n % 4u64) <= to_integer(n) by {
   rewrite(to_integer(n % 4u64), truncating_remainder(to_integer(n), to_integer(4u64)));
   have 0 <= to_integer(n) - truncating_remainder(to_integer(n), 4) by {
    reveal(adler_vector_prefix(to_integer(n)));
    deduce(0 <= adler_vector_prefix(to_integer(n)), adler_vector_prefix(to_integer(n)) == to_integer(n) - truncating_remainder(to_integer(n), 4));
   }
   deduce(0 <= to_integer(n) - truncating_remainder(to_integer(n), 4));
  }
  have to_integer(n - (n % 4u64)) == to_integer(n) - to_integer((n % 4u64));
  rewrite(to_integer(n - n % 4u64), to_integer(n) - to_integer(n % 4u64));
  rewrite(to_integer(n % 4u64), truncating_remainder(to_integer(n), to_integer(4u64)));
  reveal(adler_vector_prefix(to_integer(n)));
  all {
      0 <= (to_integer(n) - truncating_remainder(to_integer(n), to_integer(4u64))) => {
          deduce(0 <= adler_vector_prefix(to_integer(n)), adler_vector_prefix(to_integer(n)) == to_integer(n) - truncating_remainder(to_integer(n), 4));
      }
      (to_integer(n) - truncating_remainder(to_integer(n), to_integer(4u64))) <= 22204 => {
          deduce(adler_vector_prefix(to_integer(n)) <= 22204, adler_vector_prefix(to_integer(n)) == to_integer(n) - truncating_remainder(to_integer(n), 4));
      }
  }
 }
}

theorem adler_signed_small_prefix(n: uint64) {
 requires n <= 22207u64;
 ensures 0 <= (n - n % 4u64) as uint32 as int32 and (n - n % 4u64) as uint32 as int32 <= 22204 by {
  apply(adler_unsigned_small_partition(n));
  have n % 4u64 <= n by close();
  have to_integer(n - n % 4u64) <= to_integer(n) by {
   have to_integer(n % 4u64) <= to_integer(n) by deduce(n % 4u64 <= n);
   apply(integer::uint64_subtract_to_integer(n, n % 4u64));
   have 0 <= to_integer(n % 4u64) by close();
   deduce(
    to_integer(n - n % 4u64) == to_integer(n) - to_integer(n % 4u64),
    0 <= to_integer(n % 4u64)
   );
  }
  have to_integer(n - n % 4u64) <= to_integer(2147483647u64) by deduce(to_integer(n - n % 4u64) <= to_integer(n), n <= 22207u64);
  have to_integer((n - n % 4u64) as uint32 as int32) == to_integer(n - n % 4u64) by {
   deduce(0 <= to_integer(n - n % 4u64), to_integer(n - n % 4u64) <= 22204);
  }
  have 0 <= to_integer((n - n % 4u64) as uint32 as int32) by { rewrite(to_integer((n - n % 4u64) as uint32 as int32), to_integer(n - n % 4u64)); close(); }
  have to_integer((n - n % 4u64) as uint32 as int32) <= 22204 by { rewrite(to_integer((n - n % 4u64) as uint32 as int32), to_integer(n - n % 4u64)); close(); }
  all {
      0 <= (((n - (n % 4u64)) as uint32) as int32) => {
          close();
      }
      (((n - (n % 4u64)) as uint32) as int32) <= 22204 => {
          close();
      }
  }
 }
}

theorem adler_multiple_of_four(n: Integer) {
 requires 0 <= n;
 ensures truncating_remainder(n * 4, 4) == 0 by {
  apply(integer::positive_divisor_quotient_lower(n * 4, 4, n));
  have 0 < n + 1 by deduce(0 <= n);
  have n * 4 < (n + 1) * 4 by deduce();
  apply(integer::positive_divisor_quotient_strict_upper(n * 4, 4, n + 1));
  have truncating_quotient(n * 4, 4) == n by deduce(n <= truncating_quotient(n * 4, 4), truncating_quotient(n * 4, 4) < n + 1);
  apply(integer::truncation_identity(n * 4, 4));
  deduce(n * 4 == truncating_quotient(n * 4, 4) * 4 + truncating_remainder(n * 4, 4), truncating_quotient(n * 4, 4) == n);
 }
}

theorem adler_int32_multiple_of_four(n: int32, q: Integer) {
 requires 0 <= q;
 requires to_integer(n) == q * 4;
 ensures n % 4 == 0 by {
  have defined(n % 4) by close();
  have to_integer(4) != 0 by { close(); }
  apply(integer::int32_remainder_to_integer(n, 4));
  apply(adler_multiple_of_four(q));
  have to_integer(n % 4) == 0 by {
   rewrite(to_integer(n % 4), truncating_remainder(to_integer(n), to_integer(4)));
   rewrite(to_integer(n), q * 4);
   close();
  }
  close();
 }
}

theorem adler_small_prefix_divisible(n: uint64) {
 requires n <= 22207u64;
 ensures (n - n % 4u64) as uint32 as int32 % 4 == 0 by {
  apply(adler_unsigned_small_partition(n));
  have 0u64 <= n by close();
  apply(adler_small_quotient_bounds(to_integer(n), 4));
  apply(integer::truncation_identity(to_integer(n), 4));
  have n % 4u64 <= n by close();
  have to_integer(4u64) != 0 by { close(); }
  apply(integer::uint64_remainder_to_integer(n, 4u64));
  have to_integer(n - (n % 4u64)) == to_integer(n) - to_integer((n % 4u64));
  have to_integer(n - n % 4u64) == truncating_quotient(to_integer(n), 4) * 4 by {
   rewrite(to_integer(n - n % 4u64), to_integer(n) - to_integer(n % 4u64));
   rewrite(to_integer(n % 4u64), truncating_remainder(to_integer(n), to_integer(4u64)));
   deduce(to_integer(n) == truncating_quotient(to_integer(n), 4) * 4 + truncating_remainder(to_integer(n), 4));
  }
  have to_integer(n - n % 4u64) <= to_integer(n) by {
   have to_integer(n % 4u64) <= to_integer(n) by deduce(n % 4u64 <= n);
   apply(integer::uint64_subtract_to_integer(n, n % 4u64));
   have 0 <= to_integer(n % 4u64) by close();
   deduce(
    to_integer(n - n % 4u64) == to_integer(n) - to_integer(n % 4u64),
    0 <= to_integer(n % 4u64)
   );
  }
  have to_integer(n - n % 4u64) <= to_integer(2147483647u64) by deduce(to_integer(n - n % 4u64) <= to_integer(n), n <= 22207u64);
  have to_integer((n - n % 4u64) as uint32 as int32) == to_integer(n - n % 4u64) by {
   deduce(0 <= to_integer(n - n % 4u64), to_integer(n - n % 4u64) <= 22204);
  }
  have to_integer((n - n % 4u64) as uint32 as int32) == truncating_quotient(to_integer(n), 4) * 4 by {
   rewrite(to_integer((n - n % 4u64) as uint32 as int32), to_integer(n - n % 4u64));
   close();
  }
  apply(adler_int32_multiple_of_four((n - n % 4u64) as uint32 as int32, truncating_quotient(to_integer(n), 4)));
 }
}

theorem adler_uint64_bounded_equality(left: uint64, right: uint64) {
 requires to_integer(left) == to_integer(right);
 requires 0 <= to_integer(left);
 requires to_integer(left) <= 2147483647;
 requires 0 <= to_integer(right);
 requires to_integer(right) <= 2147483647;
 ensures left == right by {
  have to_integer(left) <= to_integer(9223372036854775807u64) by deduce(to_integer(left) <= 2147483647);
  have to_integer(right) <= to_integer(9223372036854775807u64) by deduce(to_integer(right) <= 2147483647);
  have to_integer(left as int64) == to_integer(left) by {
   deduce(0 <= to_integer(left), to_integer(left) <= 2147483647);
  }
  have to_integer(right as int64) == to_integer(right) by {
   deduce(0 <= to_integer(right), to_integer(right) <= 2147483647);
  }
  have to_integer(left as int64) == to_integer(right as int64) by {
   rewrite(to_integer(left as int64), to_integer(left));
   rewrite(to_integer(right as int64), to_integer(right));
   close();
  }
  deduce(left as int64 == right as int64);
 }
}

theorem adler_small_tail_metadata(n: uint64) {
 requires n <= 22207u64;
 ensures to_integer(n - (n - n % 4u64)) == to_integer(n % 4u64) by {
  have 0u64 <= n by close();
  apply(adler_small_partition(to_integer(n)));
  have n % 4u64 <= n by close();
  have to_integer(n - n % 4u64) <= to_integer(n) by {
   have to_integer(n % 4u64) <= to_integer(n) by deduce(n % 4u64 <= n);
   apply(integer::uint64_subtract_to_integer(n, n % 4u64));
   have 0 <= to_integer(n % 4u64) by close();
   deduce(
    to_integer(n - n % 4u64) == to_integer(n) - to_integer(n % 4u64),
    0 <= to_integer(n % 4u64)
   );
  }
  have to_integer(4u64) != 0 by { close(); }
  apply(integer::uint64_remainder_to_integer(n, 4u64));
  have to_integer(n - (n % 4u64)) == to_integer(n) - to_integer((n % 4u64));
  have to_integer(n - (n - n % 4u64)) == to_integer(n) - to_integer((n - n % 4u64));
  have to_integer(n - (n - n % 4u64)) == to_integer(n % 4u64) by deduce(to_integer(n - (n - n % 4u64)) == to_integer(n) - to_integer(n - n % 4u64), to_integer(n - n % 4u64) == to_integer(n) - to_integer(n % 4u64));
  have 0 <= to_integer(n % 4u64) by { rewrite(to_integer(n % 4u64), truncating_remainder(to_integer(n), to_integer(4u64))); close(); }
  have to_integer(n % 4u64) <= 2147483647 by { rewrite(to_integer(n % 4u64), truncating_remainder(to_integer(n), to_integer(4u64))); deduce(truncating_remainder(to_integer(n), 4) <= 3); }
  have 0 <= to_integer(n - (n - n % 4u64)) by { rewrite(to_integer(n - (n - n % 4u64)), to_integer(n % 4u64)); close(); }
  have to_integer(n - (n - n % 4u64)) <= 2147483647 by { rewrite(to_integer(n - (n - n % 4u64)), to_integer(n % 4u64)); close(); }
  apply(adler_uint64_bounded_equality(n - (n - n % 4u64), n % 4u64));
 }
 ensures n % 4u64 <= 3u64 by {
  have 0u64 <= n by close();
  have to_integer(4u64) != 0 by { close(); }
  apply(integer::uint64_remainder_to_integer(n, 4u64));
  apply(integer::positive_divisor_remainder_upper(to_integer(n), 4));
  have truncating_remainder(to_integer(n), 4) <= 3 by { deduce(truncating_remainder(to_integer(n), 4) <= 4 - 1); }
  have to_integer(n % 4u64) <= to_integer(3u64) by { rewrite(to_integer(n % 4u64), truncating_remainder(to_integer(n), to_integer(4u64))); close(); }
  close();
 }
}

theorem adler_small_native_prefix(n: uint64) {
 requires n <= 22207u64;
 ensures to_integer(n - n % 4u64) <= to_integer(22204u64) by {
  apply(adler_unsigned_small_partition(n));
 }
}
theorem adler_index_observation(n: uint64) {
 requires n <= 2147483647u64;
 ensures to_integer(n as uint32 as int32) == to_integer(n) by {
  have 0u64 <= n by close();
  deduce(0 <= to_integer(n), to_integer(n) <= 2147483647);
 }
}
theorem adler_small_signed_tail(n: uint64) {
 requires n <= 22207u64;
 ensures 0 <= (n % 4u64) as uint32 as int32 and (n % 4u64) as uint32 as int32 <= 3 by {
  apply(adler_small_tail_metadata(n));
  have n % 4u64 <= 2147483647u64 by deduce(n % 4u64 <= 3u64);
  apply(adler_index_observation(n % 4u64));
  have 0u64 <= n % 4u64 by close();
  have 0 <= to_integer((n % 4u64) as uint32 as int32) by { rewrite(to_integer((n % 4u64) as uint32 as int32), to_integer(n % 4u64)); close(); }
  have to_integer((n % 4u64) as uint32 as int32) <= 3 by { rewrite(to_integer((n % 4u64) as uint32 as int32), to_integer(n % 4u64)); close(); }
  all {
      0 <= (((n % 4u64) as uint32) as int32) => {
          close();
      }
      (((n % 4u64) as uint32) as int32) <= 3 => {
          close();
      }
  }
 }
}

theorem adler_signed_partition_identity(n: uint64) {
 requires n <= 22207u64;
 ensures to_integer(n as uint32 as int32) == to_integer((n - n % 4u64) as uint32 as int32 + (n % 4u64) as uint32 as int32) by {
  apply(adler_signed_small_prefix(n));
  apply(adler_small_signed_tail(n));
  apply(adler_small_native_prefix(n));
  apply(adler_small_tail_metadata(n));
  have n <= 2147483647u64 by deduce(n <= 22207u64);
  have to_integer(n - n % 4u64) <= to_integer(2147483647u64) by deduce(to_integer(n - n % 4u64) <= to_integer(22204u64));
  have n % 4u64 <= 2147483647u64 by deduce(n % 4u64 <= 3u64);
  apply(adler_index_observation(n));
  apply(adler_index_observation(n - n % 4u64));
  apply(adler_index_observation(n % 4u64));
  have n % 4u64 <= n by close();
  have to_integer(n - (n % 4u64)) == to_integer(n) - to_integer((n % 4u64));
  have to_integer((n - n % 4u64) as uint32 as int32) + to_integer((n % 4u64) as uint32 as int32) <= 2147483647 by deduce(
   (n - n % 4u64) as uint32 as int32 <= 22204, (n % 4u64) as uint32 as int32 <= 3
  );
  have to_integer((n - n % 4u64) as uint32 as int32) + to_integer((n % 4u64) as uint32 as int32) >= -2147483648 by deduce(
   0 <= (n - n % 4u64) as uint32 as int32, 0 <= (n % 4u64) as uint32 as int32
  );
  have defined((n - n % 4u64) as uint32 as int32 + (n % 4u64) as uint32 as int32) by {
   all {
    to_integer((n - n % 4u64) as uint32 as int32) + to_integer((n % 4u64) as uint32 as int32) <= 2147483647 => { close(); }
    to_integer((n - n % 4u64) as uint32 as int32) + to_integer((n % 4u64) as uint32 as int32) >= -2147483648 => { close(); }
   }
  }
  apply(integer::int32_add_to_integer((n - n % 4u64) as uint32 as int32, (n % 4u64) as uint32 as int32));
  have to_integer(n as uint32 as int32) == to_integer((n - n % 4u64) as uint32 as int32 + (n % 4u64) as uint32 as int32) by {
   rewrite(to_integer((n - n % 4u64) as uint32 as int32 + (n % 4u64) as uint32 as int32), to_integer((n - n % 4u64) as uint32 as int32) + to_integer((n % 4u64) as uint32 as int32));
   rewrite(to_integer(n as uint32 as int32), to_integer(n));
   rewrite(to_integer((n - n % 4u64) as uint32 as int32), to_integer(n - n % 4u64));
   rewrite(to_integer((n % 4u64) as uint32 as int32), to_integer(n % 4u64));
   rewrite(to_integer(n - n % 4u64), to_integer(n) - to_integer(n % 4u64));
   deduce();
  }
  close();
 }
}

theorem adler_short_integer_remainder(n: Integer, d: Integer) {
 requires 0 <= n;
 requires n < d;
 requires 1 <= d;
 requires d != 0;
 ensures truncating_remainder(n, d) == n by {
  have 0 * d <= n by deduce(0 <= n);
  have n < 1 * d by deduce(n < d);
  apply(integer::positive_divisor_quotient_lower(n, d, 0));
  apply(integer::positive_divisor_quotient_strict_upper(n, d, 1));
  have truncating_quotient(n, d) == 0 by deduce(0 <= truncating_quotient(n, d), truncating_quotient(n, d) < 1);
  apply(integer::truncation_identity(n, d));
  have truncating_quotient(n, d) * d == 0 by { rewrite(truncating_quotient(n, d), 0); close(); }
  deduce(n == truncating_quotient(n, d) * d + truncating_remainder(n, d), truncating_quotient(n, d) * d == 0);
 }
}
theorem adler_small_outer_remainder(n: uint64) {
 requires n <= 22204u64;
 ensures n % 22208u64 == n by {
  have 0u64 <= n by close();
  have to_integer(n) < 22208 by deduce(to_integer(n) <= 22204);
  apply(adler_short_integer_remainder(to_integer(n), 22208));
  have to_integer(22208u64) != 0 by { close(); }
  apply(integer::uint64_remainder_to_integer(n, 22208u64));
  have to_integer(n % 22208u64) == to_integer(n) by { rewrite(to_integer(n % 22208u64), truncating_remainder(to_integer(n), to_integer(22208u64))); close(); }
  have 0 <= to_integer(n % 22208u64) by { rewrite(to_integer(n % 22208u64), to_integer(n)); close(); }
  have to_integer(n % 22208u64) <= 2147483647 by { rewrite(to_integer(n % 22208u64), to_integer(n)); deduce(to_integer(n) <= 22204); }
  have to_integer(n) <= 2147483647 by deduce(to_integer(n) <= 22204);
  apply(adler_uint64_bounded_equality(n % 22208u64, n));
 }
}

theorem adler_native_small_prefix_divisible(n: uint64) {
 requires n <= 22207u64;
 ensures (n - n % 4u64) % 4u64 == 0u64 by {
  have 0u64 <= n by close();
  apply(adler_small_quotient_bounds(to_integer(n), 4));
  apply(adler_multiple_of_four(truncating_quotient(to_integer(n), 4)));
  apply(integer::truncation_identity(to_integer(n), 4));
  have n % 4u64 <= n by close();
  have to_integer(4u64) != 0 by { close(); }
  apply(integer::uint64_remainder_to_integer(n, 4u64));
  have to_integer(n - (n % 4u64)) == to_integer(n) - to_integer((n % 4u64));
  have to_integer(n - n % 4u64) == truncating_quotient(to_integer(n), 4) * 4 by {
   rewrite(to_integer(n - n % 4u64), to_integer(n) - to_integer(n % 4u64));
   rewrite(to_integer(n % 4u64), truncating_remainder(to_integer(n), to_integer(4u64)));
   deduce(to_integer(n) == truncating_quotient(to_integer(n), 4) * 4 + truncating_remainder(to_integer(n), 4));
  }
  apply(integer::uint64_remainder_to_integer(n - n % 4u64, 4u64));
  have to_integer((n - n % 4u64) % 4u64) == 0 by {
   rewrite(to_integer((n - n % 4u64) % 4u64), truncating_remainder(to_integer(n - n % 4u64), to_integer(4u64)));
   rewrite(to_integer(n - n % 4u64), truncating_quotient(to_integer(n), 4) * 4);
   close();
  }
  have 0 <= to_integer((n - n % 4u64) % 4u64) by deduce(to_integer((n - n % 4u64) % 4u64) == 0);
  have to_integer((n - n % 4u64) % 4u64) <= 2147483647 by deduce(to_integer((n - n % 4u64) % 4u64) == 0);
  apply(adler_uint64_bounded_equality((n - n % 4u64) % 4u64, 0u64));
 }
}

theorem adler_small_prefix_within_full(n: uint64) {
 requires n <= 22207u64;
 ensures 0 <= n as uint32 as int32 and n as uint32 as int32 <= 22207 by {
  have n <= 2147483647u64 by deduce(n <= 22207u64);
  apply(adler_index_observation(n));
  have 0u64 <= n by close();
  have 0 <= to_integer(n as uint32 as int32) by { rewrite(to_integer(n as uint32 as int32), to_integer(n)); close(); }
  have to_integer(n as uint32 as int32) <= 22207 by { rewrite(to_integer(n as uint32 as int32), to_integer(n)); deduce(to_integer(n) <= to_integer(22207u64)); }
  all {
   0 <= (n as uint32 as int32) => {
    close();
   }
   (n as uint32 as int32) <= 22207 => {
    close();
   }
  }
 }
 ensures (n - n % 4u64) as uint32 as int32 <= n as uint32 as int32 by {
  apply(adler_small_native_prefix(n));
  have n <= 2147483647u64 by close();
  have to_integer(n - n % 4u64) <= to_integer(2147483647u64) by close();
  apply(adler_index_observation(n));
  apply(adler_index_observation(n - n % 4u64));
  have n % 4u64 <= n by close();
  have to_integer(n - n % 4u64) <= to_integer(n) by {
   have to_integer(n % 4u64) <= to_integer(n) by deduce(n % 4u64 <= n);
   apply(integer::uint64_subtract_to_integer(n, n % 4u64));
   have 0 <= to_integer(n % 4u64) by close();
   deduce(
    to_integer(n - n % 4u64) == to_integer(n) - to_integer(n % 4u64),
    0 <= to_integer(n % 4u64)
   );
  }
  have to_integer((n - n % 4u64) as uint32 as int32) <= to_integer(n as uint32 as int32) by {
   rewrite(to_integer((n - n % 4u64) as uint32 as int32), to_integer(n - n % 4u64));
   rewrite(to_integer(n as uint32 as int32), to_integer(n));
   close();
  }
  close();
 }
}

theorem adler_small_tail_indices(n: uint64) {
 requires n <= 22207u64;
 ensures (n % 4u64) as uint32 as int32 <= n as uint32 as int32 by {
  apply(adler_small_prefix_within_full(n));
  apply(adler_signed_small_prefix(n));
  apply(adler_small_signed_tail(n));
  apply(adler_small_native_prefix(n));
  apply(adler_small_tail_metadata(n));
  have n <= 2147483647u64 by deduce(n <= 22207u64);
  have to_integer(n - n % 4u64) <= to_integer(2147483647u64) by deduce(to_integer(n - n % 4u64) <= to_integer(22204u64));
  have n % 4u64 <= 2147483647u64 by deduce(n % 4u64 <= 3u64);
  apply(adler_index_observation(n));
  apply(adler_index_observation(n - n % 4u64));
  apply(adler_index_observation(n % 4u64));
  have n % 4u64 <= n by close();
  have to_integer((n % 4u64) as uint32 as int32) <= to_integer(n as uint32 as int32) by {
   rewrite(to_integer((n % 4u64) as uint32 as int32), to_integer(n % 4u64));
   rewrite(to_integer(n as uint32 as int32), to_integer(n));
   close();
  }
  close();
 }
 ensures to_integer(n as uint32 as int32 - (n % 4u64) as uint32 as int32) == to_integer((n - n % 4u64) as uint32 as int32) by {
  apply(adler_small_prefix_within_full(n));
  apply(adler_signed_small_prefix(n));
  apply(adler_small_signed_tail(n));
  apply(adler_small_native_prefix(n));
  apply(adler_small_tail_metadata(n));
  have n <= 2147483647u64 by deduce(n <= 22207u64);
  have to_integer(n - n % 4u64) <= to_integer(2147483647u64) by deduce(to_integer(n - n % 4u64) <= to_integer(22204u64));
  have n % 4u64 <= 2147483647u64 by deduce(n % 4u64 <= 3u64);
  apply(adler_index_observation(n));
  apply(adler_index_observation(n - n % 4u64));
  apply(adler_index_observation(n % 4u64));
  have n % 4u64 <= n by close();
  have to_integer(n - (n % 4u64)) == to_integer(n) - to_integer((n % 4u64));
  have to_integer(n as uint32 as int32) - to_integer((n % 4u64) as uint32 as int32) <= 2147483647 by deduce(
   n as uint32 as int32 <= 22207, 0 <= (n % 4u64) as uint32 as int32
  );
  have to_integer(n as uint32 as int32) - to_integer((n % 4u64) as uint32 as int32) >= -2147483648 by deduce(
   0 <= n as uint32 as int32, (n % 4u64) as uint32 as int32 <= 3
  );
  have defined(n as uint32 as int32 - (n % 4u64) as uint32 as int32) by {
   all {
    to_integer(n as uint32 as int32) - to_integer((n % 4u64) as uint32 as int32) <= 2147483647 => { close(); }
    to_integer(n as uint32 as int32) - to_integer((n % 4u64) as uint32 as int32) >= -2147483648 => { close(); }
   }
  }
  apply(integer::int32_subtract_to_integer(n as uint32 as int32, (n % 4u64) as uint32 as int32));
  have to_integer(n as uint32 as int32 - (n % 4u64) as uint32 as int32) == to_integer((n - n % 4u64) as uint32 as int32) by {
   rewrite(to_integer(n as uint32 as int32 - (n % 4u64) as uint32 as int32), to_integer(n as uint32 as int32) - to_integer((n % 4u64) as uint32 as int32));
   rewrite(to_integer(n as uint32 as int32), to_integer(n));
   rewrite(to_integer((n % 4u64) as uint32 as int32), to_integer(n % 4u64));
   rewrite(to_integer((n - n % 4u64) as uint32 as int32), to_integer(n - n % 4u64));
   rewrite(to_integer(n - n % 4u64), to_integer(n) - to_integer(n % 4u64));
   deduce();
  }
  close();
 }
 ensures to_integer(n as uint32 as int32 - (n - n % 4u64) as uint32 as int32) == to_integer((n % 4u64) as uint32 as int32) by {
  apply(adler_small_prefix_within_full(n));
  apply(adler_signed_small_prefix(n));
  apply(adler_small_signed_tail(n));
  apply(adler_small_native_prefix(n));
  apply(adler_small_tail_metadata(n));
  have n <= 2147483647u64 by deduce(n <= 22207u64);
  have to_integer(n - n % 4u64) <= to_integer(2147483647u64) by deduce(to_integer(n - n % 4u64) <= to_integer(22204u64));
  have n % 4u64 <= 2147483647u64 by deduce(n % 4u64 <= 3u64);
  apply(adler_index_observation(n));
  apply(adler_index_observation(n - n % 4u64));
  apply(adler_index_observation(n % 4u64));
  have n % 4u64 <= n by close();
  have to_integer(n - (n % 4u64)) == to_integer(n) - to_integer((n % 4u64));
  have to_integer(n as uint32 as int32) - to_integer((n - n % 4u64) as uint32 as int32) <= 2147483647 by deduce(
   n as uint32 as int32 <= 22207, 0 <= (n - n % 4u64) as uint32 as int32
  );
  have to_integer(n as uint32 as int32) - to_integer((n - n % 4u64) as uint32 as int32) >= -2147483648 by deduce(
   0 <= n as uint32 as int32, (n - n % 4u64) as uint32 as int32 <= 22204
  );
  have defined(n as uint32 as int32 - (n - n % 4u64) as uint32 as int32) by {
   all {
    to_integer(n as uint32 as int32) - to_integer((n - n % 4u64) as uint32 as int32) <= 2147483647 => { close(); }
    to_integer(n as uint32 as int32) - to_integer((n - n % 4u64) as uint32 as int32) >= -2147483648 => { close(); }
   }
  }
  apply(integer::int32_subtract_to_integer(n as uint32 as int32, (n - n % 4u64) as uint32 as int32));
  have to_integer(n as uint32 as int32 - (n - n % 4u64) as uint32 as int32) == to_integer((n % 4u64) as uint32 as int32) by {
   rewrite(to_integer(n as uint32 as int32 - (n - n % 4u64) as uint32 as int32), to_integer(n as uint32 as int32) - to_integer((n - n % 4u64) as uint32 as int32));
   rewrite(to_integer(n as uint32 as int32), to_integer(n));
   rewrite(to_integer((n % 4u64) as uint32 as int32), to_integer(n % 4u64));
   rewrite(to_integer((n - n % 4u64) as uint32 as int32), to_integer(n - n % 4u64));
   rewrite(to_integer(n - n % 4u64), to_integer(n) - to_integer(n % 4u64));
   deduce();
  }
  close();
 }
}


import click::integer;

// Bounds for the unchanged zero-to-three-byte scalar tail.
// Consumption is an observation of the stored iterator, without a runtime counter.

function adler_tail_consumed(total: int32, remaining: int32) -> Integer {
 to_integer(total) - to_integer(remaining)
}
function adler_tail_a_ceiling(consumed: Integer) -> Integer {
 327600 + 255 * consumed
}
function adler_tail_b_ceiling(consumed: Integer) -> Integer {
 1506966 + 328365 * consumed
}
theorem adler_tail_index_before_next(total: int32, remaining: int32) {
 requires 1 <= remaining;
 requires total <= 3;
 ensures adler_tail_consumed(total, remaining) <= 2 by {
  reveal(adler_tail_consumed(total, remaining));
  rewrite(adler_tail_consumed(total, remaining), ((to_integer(total) - to_integer(remaining)) : Integer));
  deduce(1 <= to_integer(remaining), to_integer(total) <= 3);
 }
}
theorem adler_tail_ceiling_before_next(k: Integer) {
 requires k <= 2;
 ensures adler_tail_a_ceiling(k) <= 328110 by {
  reveal(adler_tail_a_ceiling(k));
  rewrite(adler_tail_a_ceiling(k), ((327600 + (255 * to_integer(k))) : Integer)); deduce(k <= 2);
 }
 ensures adler_tail_b_ceiling(k) <= 2163696 by {
  reveal(adler_tail_b_ceiling(k));
  rewrite(adler_tail_b_ceiling(k), ((1506966 + (328365 * to_integer(k))) : Integer)); deduce(k <= 2);
 }
}
theorem adler_tail_ceiling_increments(k: Integer) {
 ensures adler_tail_a_ceiling(k + 1) == adler_tail_a_ceiling(k) + 255 by {
  reveal(adler_tail_a_ceiling(k + 1));
  rewrite(adler_tail_a_ceiling(k + 1), ((327600 + (255 * to_integer((k + 1)))) : Integer));
  reveal(adler_tail_a_ceiling(k));
  rewrite(adler_tail_a_ceiling(k), ((327600 + (255 * to_integer(k))) : Integer));
  apply(integer::multiply_add_left(255, k, 1));
  rewrite(255 * (k + 1), 255 * k + 255 * 1);
  deduce();
 }
 ensures adler_tail_b_ceiling(k + 1) == adler_tail_b_ceiling(k) + 328365 by {
  reveal(adler_tail_b_ceiling(k + 1));
  rewrite(adler_tail_b_ceiling(k + 1), ((1506966 + (328365 * to_integer((k + 1)))) : Integer));
  reveal(adler_tail_b_ceiling(k));
  rewrite(adler_tail_b_ceiling(k), ((1506966 + (328365 * to_integer(k))) : Integer));
  apply(integer::multiply_add_left(328365, k, 1));
  rewrite(328365 * (k + 1), 328365 * k + 328365 * 1);
  deduce();
 }
}
theorem adler_tail_a_next(k: Integer, a: Integer, byte: Integer) {
 requires k <= 2;
 requires a <= adler_tail_a_ceiling(k);
 requires byte <= 255;
 ensures a + byte <= 328365 by {
  apply(adler_tail_ceiling_before_next(k));
  deduce(a <= adler_tail_a_ceiling(k), adler_tail_a_ceiling(k) <= 328110, byte <= 255);
 }
 ensures a + byte <= adler_tail_a_ceiling(k + 1) by {
  apply(adler_tail_ceiling_increments(k));
  rewrite(adler_tail_a_ceiling(k + 1), adler_tail_a_ceiling(k) + 255);
  deduce(a <= adler_tail_a_ceiling(k), byte <= 255);
 }
}
theorem adler_tail_b_next(k: Integer, a: Integer, b: Integer, byte: Integer) {
 requires k <= 2;
 requires a <= adler_tail_a_ceiling(k);
 requires b <= adler_tail_b_ceiling(k);
 requires byte <= 255;
 ensures b + a + byte <= 2492061 by {
  apply(adler_tail_ceiling_before_next(k));
  apply(adler_tail_a_next(k, a, byte));
  deduce(b <= adler_tail_b_ceiling(k), adler_tail_b_ceiling(k) <= 2163696, a + byte <= 328365);
 }
 ensures b + a + byte <= adler_tail_b_ceiling(k + 1) by {
  apply(adler_tail_a_next(k, a, byte));
  apply(adler_tail_ceiling_increments(k));
  rewrite(adler_tail_b_ceiling(k + 1), adler_tail_b_ceiling(k) + 328365);
  deduce(b <= adler_tail_b_ceiling(k), a + byte <= 328365);
 }
}
theorem adler_tail_iterator_step(total: int32, remaining: int32, a: Integer, b: Integer, byte: Integer) {
 requires 1 <= remaining;
 requires total <= 3;
 requires a <= adler_tail_a_ceiling(adler_tail_consumed(total, remaining));
 requires b <= adler_tail_b_ceiling(adler_tail_consumed(total, remaining));
 requires byte <= 255;
 ensures a + byte <= 4294967295 by {
  apply(adler_tail_index_before_next(total, remaining));
  apply(adler_tail_a_next(adler_tail_consumed(total, remaining), a, byte));
  deduce(a + byte <= 328365);
 }
 ensures b + a + byte <= 4294967295 by {
  apply(adler_tail_index_before_next(total, remaining));
  apply(adler_tail_b_next(adler_tail_consumed(total, remaining), a, b, byte));
  deduce(b + a + byte <= 2492061);
 }
 ensures a + byte <= adler_tail_a_ceiling(adler_tail_consumed(total, remaining) + 1) by {
  apply(adler_tail_index_before_next(total, remaining));
  apply(adler_tail_a_next(adler_tail_consumed(total, remaining), a, byte));
  close();
 }
 ensures b + a + byte <= adler_tail_b_ceiling(adler_tail_consumed(total, remaining) + 1) by {
  apply(adler_tail_index_before_next(total, remaining));
  apply(adler_tail_b_next(adler_tail_consumed(total, remaining), a, b, byte));
  close();
 }
}
theorem adler_tail_remaining_progress(total: int32, remaining: int32) {
 requires 1 <= remaining;
 requires remaining <= total;
 requires total <= 3;
 ensures adler_tail_consumed(total, remaining - 1) == adler_tail_consumed(total, remaining) + 1 by {
  have defined(remaining - 1) by deduce(1 <= remaining, remaining <= total, total <= 3);
  have to_integer(remaining - 1) == to_integer(remaining) - to_integer(1);
  reveal(adler_tail_consumed(total, remaining - 1));
  rewrite(adler_tail_consumed(total, remaining - 1), ((to_integer(total) - to_integer(((remaining - 1) as int32))) : Integer));
  reveal(adler_tail_consumed(total, remaining));
  rewrite(adler_tail_consumed(total, remaining), ((to_integer(total) - to_integer(remaining)) : Integer));
  deduce(to_integer(remaining - 1) == to_integer(remaining) - to_integer(1));
 }
}

import click::integer;

// The 32-bit view of a 64-bit iterator count.
// A chunk iterator counts its remaining bytes as `usize`. The lane and tail
// bound libraries state their ceilings over an `int32` count; within one
// batch the count is at most 22208, where the view `count as uint32 as int32`
// is the count itself. These carry the iterator's 64-bit facts to that view.

theorem adler_count_observation(r: uint64) {
 requires r <= 22208u64;
 ensures to_integer(r as uint32 as int32) == to_integer(r) by {
  have 0u64 <= r by close();
  deduce(0 <= to_integer(r), to_integer(r) <= 22208);
 }
}
theorem adler_count_bounds(r: uint64) {
 requires r <= 22208u64;
 ensures 0 <= r as uint32 as int32 and r as uint32 as int32 <= 22208 by {
  apply(adler_count_observation(r));
  have 0u64 <= r by close();
  have 0 <= to_integer(r as uint32 as int32) by { rewrite(to_integer(r as uint32 as int32), to_integer(r)); close(); }
  have to_integer(r as uint32 as int32) <= 22208 by { rewrite(to_integer(r as uint32 as int32), to_integer(r)); close(); }
  all {
      0 <= ((r as uint32) as int32) => {
          close();
      }
      ((r as uint32) as int32) <= 22208 => {
          close();
      }
  }
 }
}
theorem adler_count_at_least(r: uint64, k: uint64) {
 requires k <= r;
 requires r <= 22208u64;
 ensures k as uint32 as int32 <= r as uint32 as int32 by {
  have k <= 22208u64 by deduce(k <= r, r <= 22208u64);
  apply(adler_count_observation(r));
  apply(adler_count_observation(k));
  have to_integer(k as uint32 as int32) <= to_integer(r as uint32 as int32) by {
   rewrite(to_integer(k as uint32 as int32), to_integer(k));
   rewrite(to_integer(r as uint32 as int32), to_integer(r));
   close();
  }
  close();
 }
}
theorem adler_count_step(r: uint64, k: uint64) {
 requires k <= r;
 requires r <= 22208u64;
 ensures to_integer((r - k) as uint32 as int32) == to_integer(r as uint32 as int32 - k as uint32 as int32) by {
  have k <= 22208u64 by deduce(k <= r, r <= 22208u64);
  have to_integer(r - k) <= to_integer(22208u64) by deduce(k <= r, r <= 22208u64);
  apply(adler_count_observation(r));
  apply(adler_count_observation(k));
  apply(adler_count_observation(r - k));
  apply(adler_count_bounds(r));
  apply(adler_count_bounds(k));
  apply(adler_count_at_least(r, k));
  have to_integer(r - k) == to_integer(r) - to_integer(k);
  have to_integer((r as uint32 as int32) - (k as uint32 as int32)) == to_integer((r as uint32 as int32)) - to_integer((k as uint32 as int32));
  have to_integer((r - k) as uint32 as int32) == to_integer(r as uint32 as int32 - k as uint32 as int32) by {
   rewrite(to_integer((r - k) as uint32 as int32), to_integer(r - k));
   rewrite(to_integer(r - k), to_integer(r) - to_integer(k));
   rewrite(to_integer(r as uint32 as int32 - k as uint32 as int32), to_integer(r as uint32 as int32) - to_integer(k as uint32 as int32));
   rewrite(to_integer(r as uint32 as int32), to_integer(r));
   rewrite(to_integer(k as uint32 as int32), to_integer(k));
   close();
  }
  close();
 }
}
theorem adler_count_lane_step(r: uint64) {
 requires 4u64 <= r;
 requires r <= 22208u64;
 ensures 4 <= r as uint32 as int32 by {
  apply(adler_count_at_least(r, 4u64));
  deduce(4u64 as uint32 as int32 <= r as uint32 as int32);
 }
 ensures to_integer((r - 4u64) as uint32 as int32) == to_integer(r as uint32 as int32 - 4) by {
  apply(adler_count_step(r, 4u64));
  deduce(to_integer((r - 4u64) as uint32 as int32) == to_integer(r as uint32 as int32 - 4u64 as uint32 as int32));
 }
}
theorem adler_count_tail_step(r: uint64) {
 requires 1u64 <= r;
 requires r <= 22208u64;
 ensures 1 <= r as uint32 as int32 by {
  apply(adler_count_at_least(r, 1u64));
  deduce(1u64 as uint32 as int32 <= r as uint32 as int32);
 }
 ensures to_integer((r - 1u64) as uint32 as int32) == to_integer(r as uint32 as int32 - 1) by {
  apply(adler_count_step(r, 1u64));
  deduce(to_integer((r - 1u64) as uint32 as int32) == to_integer(r as uint32 as int32 - 1u64 as uint32 as int32));
 }
}
theorem adler_count_zero(r: uint64) {
 requires r <= 22208u64;
 requires r as uint32 as int32 == 0;
 ensures r == 0u64 by {
  apply(adler_count_observation(r));
  have to_integer(r as uint32 as int32) == 0 by { rewrite(r as uint32 as int32, 0); close(); }
  have to_integer(r) == 0 by deduce(to_integer(r as uint32 as int32) == to_integer(r), to_integer(r as uint32 as int32) == 0);
  have to_integer(r) == to_integer(0u64) by deduce(to_integer(r) == 0);
  close();
 }
}

// Within the checked small-count range, the native cursor and the signed
// specification index denote exactly the same byte address.
theorem adler_count_byte_pointer(base: const uint8*, count: uint64) {
 requires count <= 22208u64;
 ensures base + count == base + count as uint32 as int32 by {
  apply(adler_count_observation(count));
  have count <= 2147483647u64 by deduce(count <= 22208u64);
  have to_integer(count as int32) == to_integer(count) by close();
  have (count as int32) == count as uint32 as int32 by deduce(to_integer(count as int32) == to_integer(count), to_integer(count as uint32 as int32) == to_integer(count));
  have base + count == base + (count as int32) by close();
  rewrite(count as int32, count as uint32 as int32);
  close();
 }
}

// Read equality first, then transport the native byte into the Integer spec.
theorem adler_count_byte_observation(bytes: uint8[], count: uint64) {
 requires count <= 22208u64;
 ensures to_integer(bytes[count] as int32) == to_integer(bytes[count as uint32 as int32] as int32) by {
  apply(adler_count_byte_pointer(bytes, count));
  have bytes[count] == bytes[count as uint32 as int32] by deduce(bytes + count == bytes + count as uint32 as int32);
  rewrite(bytes[count], bytes[count as uint32 as int32]);
  close();
 }
}
theorem adler_count_chunk_byte_observation(bytes: uint8[], count: uint64, lane: int32) {
 requires count <= 22204u64;
 requires 0 <= lane;
 requires lane <= 3;
 ensures to_integer((bytes + count)[lane] as int32) == to_integer(bytes[count as uint32 as int32 + lane] as int32) by {
  have count <= 22208u64 by deduce(count <= 22204u64);
  apply(adler_count_byte_pointer(bytes, count));
  apply(adler_count_bounds(count));
  have count as uint32 as int32 <= 22204;
  have defined(count as uint32 as int32 + lane);
  have bytes + count + lane == bytes + (count as uint32 as int32 + lane) by {
   rewrite(bytes + count, bytes + count as uint32 as int32);
   deduce(defined(count as uint32 as int32 + lane));
  }
  have (bytes + count)[lane] == bytes[count as uint32 as int32 + lane] by deduce(bytes + count + lane == bytes + (count as uint32 as int32 + lane));
  rewrite((bytes + count)[lane], bytes[count as uint32 as int32 + lane]);
  close();
 }
}

// After Next has consumed four bytes, recover their positions from the actual
// remaining count. No auxiliary processed count supplies the input position.
theorem adler_count_previous_chunk_byte_observation(bytes: uint8[], total: uint64, remaining: uint64, lane: int32) {
 requires remaining <= total;
 requires to_integer(4u64) <= to_integer(total - remaining);
 requires total <= 22204u64;
 requires 0 <= remaining as uint32 as int32;
 requires remaining as uint32 as int32 <= total as uint32 as int32;
 requires total as uint32 as int32 <= 22204;
 requires 0 <= lane;
 requires lane <= 3;
 ensures to_integer((bytes + (total - remaining - 4u64))[lane] as int32) == to_integer(bytes[(total as uint32 as int32 - remaining as uint32 as int32) - 4 + lane] as int32) by {
  have total <= 22208u64 by deduce(total <= 22204u64);
  have to_integer(total - remaining) <= to_integer(22208u64) by deduce(remaining <= total, total <= 22204u64);
  have to_integer(total - remaining - 4u64) <= to_integer(22204u64) by deduce(remaining <= total, to_integer(4u64) <= to_integer(total - remaining), total <= 22204u64);
  apply(adler_count_step(total, remaining));
  apply(adler_count_lane_step(total - remaining));
  apply(adler_count_chunk_byte_observation(bytes, total - remaining - 4u64, lane));
  have to_integer((total - remaining - 4u64) as uint32 as int32) == to_integer((total as uint32 as int32 - remaining as uint32 as int32) - 4) by {
   rewrite(to_integer((total - remaining - 4u64) as uint32 as int32), to_integer((total - remaining) as uint32 as int32 - 4));
   rewrite(to_integer((total - remaining) as uint32 as int32), to_integer(total as uint32 as int32 - remaining as uint32 as int32));
   close();
  }
  have to_integer((total as uint32 as int32 - remaining as uint32 as int32) - 4) == to_integer((total - remaining - 4u64) as uint32 as int32) by deduce(to_integer((total - remaining - 4u64) as uint32 as int32) == to_integer((total as uint32 as int32 - remaining as uint32 as int32) - 4));
  rewrite(to_integer((total as uint32 as int32 - remaining as uint32 as int32) - 4), to_integer((total - remaining - 4u64) as uint32 as int32));
  close();
 }
}

// Exact prefix advance used by the deferred scalar B contribution.
theorem adler_small_prefix_integer_advance(total: int32, remaining: int32) {
 requires 0 <= remaining;
 requires remaining <= total;
 requires total <= 22204;
 requires 4 <= to_integer(total - remaining);
 ensures to_integer(total - remaining) == to_integer((total - remaining) - 4) + 4 by {
  have defined(total - remaining);
  have defined(total - remaining) by close();
  have defined((total - remaining) - 4);
  have to_integer((total - remaining) - 4) == to_integer((total - remaining)) - to_integer(4);
  deduce(to_integer((total - remaining) - 4) == to_integer(total - remaining) - to_integer(4));
 }
}

// Recover the scalar byte from the actual post-Next remaining count.
theorem adler_count_previous_byte_observation(bytes: uint8[], total: uint64, remaining: uint64) {
 requires remaining <= total;
 requires to_integer(1u64) <= to_integer(total - remaining);
 requires total <= 22207u64;
 requires 0 <= remaining as uint32 as int32;
 requires remaining as uint32 as int32 <= total as uint32 as int32;
 requires total as uint32 as int32 <= 22207;
 ensures to_integer((bytes + (total - remaining - 1u64))[0] as int32) == to_integer(bytes[(total as uint32 as int32 - remaining as uint32 as int32) - 1] as int32) by {
  have total <= 22208u64 by deduce(total <= 22207u64);
  have to_integer(total - remaining) <= to_integer(22208u64) by deduce(remaining <= total, total <= 22207u64);
  have to_integer(total - remaining - 1u64) <= to_integer(22207u64) by deduce(remaining <= total, to_integer(1u64) <= to_integer(total - remaining), total <= 22207u64);
  apply(adler_count_step(total, remaining));
  apply(adler_count_tail_step(total - remaining));
  have to_integer(total - remaining - 1u64) <= to_integer(22208u64) by deduce(to_integer(total - remaining - 1u64) <= to_integer(22207u64));
  apply(adler_count_byte_observation(bytes, total - remaining - 1u64));
  have to_integer((total - remaining - 1u64) as uint32 as int32) == to_integer((total as uint32 as int32 - remaining as uint32 as int32) - 1) by {
   rewrite(to_integer((total - remaining - 1u64) as uint32 as int32), to_integer((total - remaining) as uint32 as int32 - 1));
   rewrite(to_integer((total - remaining) as uint32 as int32), to_integer(total as uint32 as int32 - remaining as uint32 as int32));
   close();
  }
  have to_integer((total as uint32 as int32 - remaining as uint32 as int32) - 1) == to_integer((total - remaining - 1u64) as uint32 as int32) by deduce(to_integer((total - remaining - 1u64) as uint32 as int32) == to_integer((total as uint32 as int32 - remaining as uint32 as int32) - 1));
  rewrite(to_integer((total as uint32 as int32 - remaining as uint32 as int32) - 1), to_integer((total - remaining - 1u64) as uint32 as int32));
  close();
 }
}



import click::integer;
import click::rust::slice;

// Original compute bounds for every small-batch length and canonical seeds.
// Length is at most 22207 bytes; both initial fields are below MOD = 65521.
// The stored vector and scalar iterators supply their actual remaining state.
// Verification assembles this contract with checked helpers and arithmetic libraries.

theorem adler_uint64_self_subtract(n: uint64) { ensures n - n == 0u64 by close(); }
theorem adler_equal_byte_read(left: const uint8*, right: const uint8*, index: int32) {
    requires left == right;
    ensures left[index] == right[index] by {
        rewrite(left, right);
        close();
    }
}

theorem adler_stored_sum(value: uint32, left: uint32, right: uint32) {
    requires value == left + right;
    requires to_integer(left) + to_integer(right) <= 4294967295;
    ensures to_integer(value) == to_integer(left + right) by {
        rewrite(value, left + right);
        close();
    }
}

theorem adler_equal_stored_words(left: uint32, right: uint32) {
    requires left == right;
    ensures to_integer(left) == to_integer(right) by {
        rewrite(left, right);
        close();
    }
}

theorem adler_recombined_lane_b(total: Integer, seed: Integer, a1: Integer, a2: Integer, a3: Integer, b0: Integer, b1: Integer, b2: Integer, b3: Integer, lane0: Integer, lane1: Integer, lane2: Integer, lane3: Integer) {
    requires total == seed + lane0 + lane1 + lane2 + lane3;
    requires lane0 == b0 * 4;
    requires lane1 == b1 * 4 + (65521 - a1) * 1;
    requires lane2 == b2 * 4 + (65521 - a2) * 2;
    requires lane3 == b3 * 4 + (65521 - a3) * 3;
    ensures total == adler_lane_b(seed, a1, a2, a3, b0, b1, b2, b3) by {
        rewrite(total, seed + lane0 + lane1 + lane2 + lane3);
        rewrite(lane0, b0 * 4);
        rewrite(lane1, b1 * 4 + (65521 - a1) * 1);
        rewrite(lane2, b2 * 4 + (65521 - a2) * 2);
        rewrite(lane3, b3 * 4 + (65521 - a3) * 3);
        reveal(adler_lane_b(seed, a1, a2, a3, b0, b1, b2, b3));
        rewrite(adler_lane_b(seed, a1, a2, a3, b0, b1, b2, b3), seed + 4 * (b0 + b1 + b2 + b3) + 393126 - a1 - 2 * a2 - 3 * a3);
        deduce();
    }
}

theorem adler_count_nonincreasing(previous: uint64, current: uint64, amount: uint64) {
    requires to_integer(amount) <= to_integer(previous);
    requires current == previous - amount;
    ensures to_integer(current) <= to_integer(previous) by {
        apply(integer::uint64_subtract_to_integer(previous, amount));
        have to_integer(current) == to_integer(previous) - to_integer(amount) by {
            rewrite(current, previous - amount);
            close();
        }
        have 0 <= to_integer(amount) by close();
        have to_integer(previous) - to_integer(amount) <= to_integer(previous) by deduce(0 <= to_integer(amount));
        apply(integer::le_substitute(to_integer(previous) - to_integer(amount), to_integer(previous), to_integer(current), to_integer(previous)));
    }
}

theorem adler_signed_count_decrease(previous: uint64, current: uint64, amount: uint64) {
 requires previous <= 22208u64;
 requires amount <= previous;
 requires current <= previous;
 requires current == previous - amount;
 ensures to_integer(current as uint32 as int32) == to_integer(previous as uint32 as int32) - to_integer(amount) by {
  apply(integer::uint64_le_trans(current, previous, 22208u64));
  apply(adler_count_observation(previous));
  apply(adler_count_observation(current));
  apply(integer::uint64_subtract_to_integer(previous, amount));
  rewrite(to_integer(current as uint32 as int32), to_integer(current));
  rewrite(current, previous - amount);
  rewrite(to_integer(previous as uint32 as int32), to_integer(previous));
  close();
 }
}

theorem adler_integer_zero_times(value: Integer) {
    ensures 0 * value == 0 by {
        have 0 * value == 0 * value + 0 * value by apply(integer::multiply_add(0, 0, value));
        deduce(0 * value == 0 * value + 0 * value);
    }
}

theorem adler_initial_lane_b(seed: Integer) {
    ensures adler_lane_b(seed, 0, 0, 0, 0, 0, 0, 0) == seed + 393126 by {
        reveal(adler_lane_b(seed, 0, 0, 0, 0, 0, 0, 0));
        rewrite(adler_lane_b(seed, 0, 0, 0, 0, 0, 0, 0), seed + 4 * (0 + 0 + 0 + 0) + 393126 - 0 - 2 * 0 - 3 * 0);
        deduce();
    }
}

theorem adler_same_signed_index(left: int32, right: int32) {
    requires left == right;
    ensures to_integer(left) == to_integer(right) by {
        rewrite(left, right);
        close();
    }
}

theorem adler_tail_index_after_next(total: int32, previous: int32, current: int32) {
    requires 0 <= current;
    requires 1 <= previous;
    requires previous <= total;
    requires total <= 22207;
    requires current == previous - 1;
    ensures 1 <= total - current by {
        rewrite(current, previous - 1);
        deduce(1 <= previous, previous <= total, total <= 22207);
    }
    ensures (total - current) - 1 == total - previous by {
        rewrite(current, previous - 1);
        deduce(1 <= previous, previous <= total, total <= 22207);
    }
    ensures 0 <= (total - current) - 1 by {
        rewrite(current, previous - 1);
        deduce(1 <= previous, previous <= total, total <= 22207);
    }
    ensures (total - current) - 1 <= 2147483646 by {
        rewrite(current, previous - 1);
        deduce(1 <= previous, previous <= total, total <= 22207);
    }
    ensures (total - current) == ((total - current) - 1) + 1 by {
        rewrite(current, previous - 1);
        deduce(1 <= previous, previous <= total, total <= 22207);
    }
    ensures to_integer((total - current) - 1) <= to_integer(2147483646) by {
        have (total - current) - 1 <= 2147483646 by {
            rewrite(current, previous - 1);
            deduce(1 <= previous, previous <= total, total <= 22207);
        }
        apply(click::integer::int32_to_integer_le((total - current) - 1, 2147483646));
        close();
    }
    ensures to_integer(0) <= to_integer((total - current) - 1) by {
        have 0 <= (total - current) - 1 by {
            rewrite(current, previous - 1);
            deduce(1 <= previous, previous <= total, total <= 22207);
        }
        apply(click::integer::int32_to_integer_le(0, (total - current) - 1));
        close();
    }
}

theorem adler_narrow_residue(value: uint32) {
    requires to_integer(value) < 65521;
    ensures to_integer(value as uint16) == to_integer(value) by {
        apply(integer::add_one_le_of_lt(to_integer(value), 65521));
        have to_integer(value) <= 65535 by deduce(to_integer(value) + 1 <= 65521);
        apply(integer::to_uint16_round_trip(to_integer(value)));
        close();
    }
}
theorem adler_uint16_below_mod(value: uint16) {
    requires to_integer(value) < 65521;
    ensures value < 65521 by {
        have to_integer((65521 as uint16)) == 65521;
        deduce(to_integer(value) < 65521, to_integer((65521 as uint16)) == 65521);
    }
}
theorem adler_bounded_pointer_association(base: const uint8*, index: int32) {
 requires 0 <= index;
 requires index <= 22200;
 ensures (base + index) + 4 == base + (index + 4) by {
  have defined(index + 4) by deduce(0 <= index, index <= 22200);
  apply(integer::uint8_pointer_add_associate_int32(base, index, 4));
 }
}
theorem adler_scalar_batch_product_bound(length: uint32, seed: uint32) {
 requires length <= 22204u32;
 requires seed <= 65520u32;
 ensures to_integer(length) * to_integer(seed) <= 1454806080 by {
  have 0 <= to_integer(length);
  have to_integer(length) <= 4294967295;
  have 0 <= to_integer(seed);
  have to_integer(seed) <= 4294967295;
  deduce(0 <= to_integer(length), to_integer(length) <= 22204, 0 <= to_integer(seed), to_integer(seed) <= 65520);
 }
}
theorem adler_small_length_cast(length: uint64) {
 requires length <= 22204u64;
 ensures (length as u32) <= 22204u32 and to_integer((length as u32)) == to_integer(length) by {
  have 0u64 <= length by close();
  have 0 <= to_integer(length) by close();
  have to_integer(length) <= 4294967295 by deduce(to_integer(length) <= 22204);
  have to_integer((length as u32)) == to_integer(length) by {
   deduce(0 <= to_integer(length), to_integer(length) <= 4294967295);
  }
  have to_integer((length as u32)) <= to_integer(22204u32) by { rewrite(to_integer((length as u32)), to_integer(length)); close(); }
  close();
 }
}



theorem adler_tail_pointer_association(base: const uint8*, index: int32) {
 requires 0 <= index;
 requires index <= 22206;
 ensures (base + index) + 1 == base + (index + 1) by {
  have defined(index + 1) by deduce(0 <= index, index <= 22206);
  apply(integer::uint8_pointer_add_associate_int32(base, index, 1));
 }
}

// The remainder chunk loop counts whole four-byte chunks (`iter.len()`); the lane
// lemmas count remaining bytes. `adler_chunk_bytes` names that byte count.
function adler_chunk_bytes(count: uint64) -> uint64 { count * 4u64 }

theorem adler_chunk_bytes_value(count: uint64) {
 requires count <= 5551u64;
 ensures to_integer(adler_chunk_bytes(count)) == to_integer(count) * 4 by {
  reveal(adler_chunk_bytes(count));
  close();
 }
}
theorem adler_quarter_exact(p: uint64) {
 requires p % 4u64 == 0u64;
 ensures to_integer(p / 4u64) * 4 == to_integer(p) by {
  apply(integer::uint64_divide_to_integer(p, 4u64));
  apply(integer::uint64_remainder_to_integer(p, 4u64));
  apply(integer::truncation_identity(to_integer(p), 4));
  have to_integer(p % 4u64) == 0;
  close();
 }
}
theorem adler_chunk_bytes_initial(p: uint64) {
 requires p % 4u64 == 0u64;
 requires to_integer(p) <= 22204;
 ensures adler_chunk_bytes(p / 4u64) == p by {
  apply(adler_quarter_exact(p));
  have to_integer(p / 4u64) <= 5551;
  have p / 4u64 <= 5551u64;
  apply(adler_chunk_bytes_value(p / 4u64));
  have to_integer(adler_chunk_bytes(p / 4u64)) == to_integer(p);
  close();
 }
}
theorem adler_chunk_bytes_step(count: uint64) {
 requires 0u64 < count;
 requires count <= 5551u64;
 ensures 4u64 <= adler_chunk_bytes(count) by {
  apply(adler_chunk_bytes_value(count));
  have 4 <= to_integer(adler_chunk_bytes(count));
  close();
 }
 ensures adler_chunk_bytes(count - 1u64) == adler_chunk_bytes(count) - 4u64 by {
  apply(adler_chunk_bytes_value(count));
  have to_integer(count - 1u64) == to_integer(count) - 1;
  have to_integer(count - 1u64) <= to_integer(5551u64);
  apply(adler_chunk_bytes_value(count - 1u64));
  close();
 }
}
theorem adler_multiple_of_4_step(n: uint64) {
 requires 4u64 <= n;
 requires n % 4u64 == 0u64;
 ensures (n - 4u64) % 4u64 == 0u64 by {
  apply(integer::uint64_subtract_to_integer(n, 4u64));
  apply(integer::uint64_remainder_to_integer(n, 4u64));
  apply(integer::uint64_remainder_to_integer(n - 4u64, 4u64));
  apply(integer::truncation_identity(to_integer(n), 4));
  have to_integer(n - 4u64) == (truncating_quotient(to_integer(n), 4) - 1) * 4 + 0 by deduce(
   to_integer(n - 4u64) == to_integer(n) - 4,
   to_integer(n) == truncating_quotient(to_integer(n), 4) * 4 + truncating_remainder(to_integer(n), 4),
   to_integer(n % 4u64) == truncating_remainder(to_integer(n), 4),
   n % 4u64 == 0u64
  );
  apply(integer::nonnegative_remainder_from_reconstruction(to_integer(n - 4u64), 4, truncating_quotient(to_integer(n), 4) - 1, 0));
  rewrite(to_integer((n - 4u64) % 4u64), truncating_remainder(to_integer(n - 4u64), 4));
  close();
 }
}

theorem adler_chunk_bytes_zero() {
 ensures adler_chunk_bytes(0u64) == 0u64 by { reveal(adler_chunk_bytes(0u64)); close(); }
}
theorem adler_chunk_bytes_position(p: uint64, count: uint64) {
 requires p % 4u64 == 0u64;
 requires to_integer(p) <= 22204;
 requires count <= p / 4u64;
 ensures to_integer((p / 4u64 - count) * 4u64) == to_integer(p - adler_chunk_bytes(count)) by {
  apply(adler_quarter_exact(p));
  have to_integer(p / 4u64) <= 5551;
  have count <= 5551u64;
  apply(adler_chunk_bytes_value(count));
  have to_integer(p / 4u64 - count) == to_integer(p / 4u64) - to_integer(count);
  have to_integer((p / 4u64 - count) * 4u64) == to_integer(p / 4u64 - count) * 4;
  have to_integer(p - adler_chunk_bytes(count)) == to_integer(p) - to_integer(adler_chunk_bytes(count));
  close();
 }
}
theorem adler_small_outer_quotient(n: uint64) {
 requires to_integer(n) <= 22204;
 ensures n / 22208u64 == 0u64 by {
  have 0 <= to_integer(n);
  have 0 * 22208 <= to_integer(n);
  have to_integer(n) < 1 * 22208;
  apply(integer::positive_divisor_quotient_lower(to_integer(n), 22208, 0));
  apply(integer::positive_divisor_quotient_strict_upper(to_integer(n), 22208, 1));
  apply(integer::uint64_divide_to_integer(n, 22208u64));
  have to_integer(n / 22208u64) == 0;
  close();
 }
}
theorem adler_remainder_chunk_step(p: uint64, count: uint64, passes: Integer) {
 requires p % 4u64 == 0u64;
 requires to_integer(p) <= 22204;
 requires 0u64 < count;
 requires 0 <= passes;
 requires to_integer(count) + passes == to_integer(p / 4u64);
 ensures count <= p / 4u64 by close();
 ensures to_integer(p / 4u64 - count) == passes by {
  have count <= p / 4u64;
  have to_integer(p / 4u64 - count) == to_integer(p / 4u64) - to_integer(count);
  close();
 }
 ensures to_integer(p / 4u64 - count) == passes + to_integer(0u64) by {
  have count <= p / 4u64;
  have to_integer(p / 4u64 - count) == to_integer(p / 4u64) - to_integer(count);
  close();
 }
 ensures p / 4u64 - count < p / 4u64 by {
  have count <= p / 4u64;
  have to_integer(p / 4u64 - count) == to_integer(p / 4u64) - to_integer(count);
  have to_integer(p / 4u64 - count) < to_integer(p / 4u64);
  close();
 }
 ensures to_integer(p / 4u64 - count) < to_integer(p / 4u64) by {
  have count <= p / 4u64;
  have to_integer(p / 4u64 - count) == to_integer(p / 4u64) - to_integer(count);
  close();
 }
 ensures count <= 5551u64 by {
  apply(adler_quarter_exact(p));
  have to_integer(p / 4u64) <= 5551;
  close();
 }
 ensures to_integer((p / 4u64 - count) * 4u64) < to_integer(p) by {
  apply(adler_quarter_exact(p));
  have count <= p / 4u64;
  have to_integer(p / 4u64) <= 5551;
  have to_integer(p / 4u64 - count) == to_integer(p / 4u64) - to_integer(count);
  have to_integer((p / 4u64 - count) * 4u64) == to_integer(p / 4u64 - count) * 4;
  close();
 }
 ensures to_integer((p / 4u64 - count) * 4u64 + 3u64) < to_integer(p) by {
  apply(adler_quarter_exact(p));
  have count <= p / 4u64;
  have to_integer(p / 4u64) <= 5551;
  have to_integer(p / 4u64 - count) == to_integer(p / 4u64) - to_integer(count);
  have to_integer((p / 4u64 - count) * 4u64) == to_integer(p / 4u64 - count) * 4;
  have to_integer((p / 4u64 - count) * 4u64 + 3u64) == to_integer((p / 4u64 - count) * 4u64) + 3;
  close();
 }
}
theorem adler_chunk_bytes_next(count: uint64, next: uint64) {
 requires 0u64 < count;
 requires count <= 5551u64;
 requires to_integer(next) == to_integer(count) - 1;
 ensures to_integer(adler_chunk_bytes(next)) == to_integer(adler_chunk_bytes(count)) - 4 by {
  apply(adler_chunk_bytes_value(count));
  have next <= 5551u64;
  apply(adler_chunk_bytes_value(next));
  close();
 }
}
theorem adler_uint64_pointer_association(base: const uint8*, p: uint64, q: uint64) {
 requires to_integer(p) + to_integer(q) <= 18446744073709551615;
 ensures (base + p) + q == base + (p + q) by {
  apply(integer::uint64_add_to_integer(p, q));
  deduce(to_integer(p + q) == to_integer(p) + to_integer(q));
 }
}
theorem adler_tail_pointer_position(base: const uint8*, p: uint64, n: uint64, r: uint64) {
 requires to_integer(p) <= to_integer(n);
 requires to_integer(r) <= to_integer(n - p);
 ensures (base + p) + ((n - p) - r) == base + (n - r) by {
  have to_integer(n - p) == to_integer(n) - to_integer(p);
  have to_integer((n - p) - r) == to_integer(n - p) - to_integer(r);
  have to_integer(r) <= to_integer(n);
  have to_integer(n - r) == to_integer(n) - to_integer(r);
  have to_integer(p + ((n - p) - r)) == to_integer(p) + to_integer((n - p) - r);
  have to_integer(p + ((n - p) - r)) == to_integer(n - r);
  have to_integer(p) + to_integer((n - p) - r) <= 18446744073709551615;
  apply(adler_uint64_pointer_association(base, p, (n - p) - r));
  rewrite((base + p) + ((n - p) - r), base + (p + ((n - p) - r)));
  deduce(to_integer(p + ((n - p) - r)) == to_integer(n - r));
 }
}
theorem adler_tail_read_offset(p: uint64, n: uint64, length: uint64, r: uint64) {
 requires to_integer(p) <= to_integer(n);
 requires to_integer(length) == to_integer(n - p);
 requires 1u64 <= r;
 requires r <= length;
 ensures to_integer(p + (length - r)) < to_integer(n) by {
  have to_integer(n - p) == to_integer(n) - to_integer(p);
  have to_integer(length - r) == to_integer(length) - to_integer(r);
  have to_integer(p) + to_integer(length - r) <= 18446744073709551615;
  apply(integer::uint64_add_to_integer(p, length - r));
  close();
 }
}

impl adler2::Adler32 {
    fn compute(&mut self, bytes: &[u8]) {
     requires bytes.len() <= 22207u64;
     requires bytes.len() < 22208u64;
     requires (self.a as u32) <= 65520u32;
     requires (self.b as u32) <= 65520u32;
     owns self.a;
     owns self.b;
     views *bytes;
     ensures self.a < 65521;
     ensures self.b < 65521;
     ensures to_integer(self.a) == old(adler_spec_a(bytes.as_ptr(), ((bytes.len() as u32) as i32), old(to_integer((self.a as u32)))));
     ensures to_integer(self.b) == old(adler_spec_b(bytes.as_ptr(), ((bytes.len() as u32) as i32), old(to_integer((self.a as u32))), old(to_integer((self.b as u32)))));
    } by {
     apply(adler_signed_small_prefix(bytes.len()));
     apply(adler_small_prefix_divisible(bytes.len()));
     apply(adler_native_small_prefix_divisible(bytes.len()));
     apply(adler_small_native_prefix(bytes.len()));
     apply(adler_small_tail_metadata(bytes.len()));
     apply(adler_small_signed_tail(bytes.len()));
     apply(adler_signed_partition_identity(bytes.len()));
     have bytes.len() % 4u64 <= bytes.len() by close();
     have bytes.len() - bytes.len() % 4u64 <= bytes.len();
     apply(adler_small_outer_remainder(bytes.len() - bytes.len() % 4u64));
     have bytes.len() <= 2147483647u64 by { apply(integer::uint64_le_trans(bytes.len(), 22207u64, 2147483647u64)); }
     have 0 <= old((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) by deduce(0 <= (((bytes.len() - bytes.len() % 4u64) as u32) as i32));
     have old((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) <= 22204 by deduce((((bytes.len() - bytes.len() % 4u64) as u32) as i32) <= 22204);
     have old((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) % 4 == 0 by deduce((((bytes.len() - bytes.len() % 4u64) as u32) as i32) % 4 == 0);
     have bytes.len() % 4u64 <= bytes.len() by close();
     have bytes.len() - bytes.len() % 4u64 <= bytes.len();
     have bytes.len() - bytes.len() % 4u64 <= 2147483647u64 by deduce(bytes.len() - bytes.len() % 4u64 <= bytes.len(), bytes.len() <= 2147483647u64);
     have to_integer((bytes.len())) <= to_integer(22207u64);
     have bytes.len() < 22208u64 by close();
     have exists (n: uint64) { n == bytes.len() } by { witness(bytes.len()); close(); }
     let backing_length = obtain(exists (n: uint64) { n == bytes.len() });
     have backing_length <= 22207u64 by {
      rewrite(backing_length, bytes.len());
      close();
     }
     apply(adler_unsigned_small_partition(backing_length));
     apply(adler_native_small_prefix_divisible(backing_length));
     let input_bytes = function.entry;
     have forall (k: int32) { 0 <= k and k < ((bytes.len() as u32) as i32) implies at(input_bytes, bytes[k]) == old(bytes[k]) } by {
      intro() { intro() { close(); } }
     }
     step_until(assignment(b, 0).entry); step();
     have a == old((self.a as u32));
     have a <= 65520u32 by { rewrite(a, old((self.a as u32))); close(); }
     have b == old((self.b as u32));
     have b <= 65520u32 by { rewrite(b, old((self.b as u32))); close(); }
     step_until(statement(7).entry);
     have bytes.len() % 22208u64 <= bytes.len();
     apply(integer::uint64_subtract_to_integer(bytes.len(), bytes.len() % 22208u64));
     have to_integer(bytes.len() - bytes.len() % 22208u64) <= to_integer(bytes.len()) by {
      rewrite(to_integer(bytes.len() - bytes.len() % 22208u64), to_integer(bytes.len()) - to_integer(bytes.len() % 22208u64));
      have 0 <= to_integer(bytes.len() % 22208u64);
      apply(integer::subtract_left_order(0, to_integer(bytes.len() % 22208u64), to_integer(bytes.len())));
      deduce(to_integer(bytes.len()) - to_integer(bytes.len() % 22208u64) <= to_integer(bytes.len()) - 0);
     }
     have to_integer(bytes.len()) <= to_integer(old(bytes.len()));
     apply(integer::le_trans(to_integer(bytes.len() - bytes.len() % 22208u64), to_integer(bytes.len()), to_integer(old(bytes.len()))));
     step_until(loop(0).entry);
     have separate(memory((a_vec as (uint8 *))[0..16]), memory(bytes[0u64..bytes.len()])) by close();
     have separate(memory((b_vec as (uint8 *))[0..16]), memory(bytes[0u64..bytes.len()])) by close();
     have loop(0).iter.chunk_size == 22208u64 by close();
     have backing_length == old(bytes.len()) by close();
     have bytes.len() == backing_length - backing_length % 4u64 by {
      rewrite(backing_length, old(bytes.len()));
      close();
     }
     have bytes.len() % 4u64 == 0u64 by {
      rewrite(bytes.len(), backing_length - backing_length % 4u64);
      deduce((backing_length - backing_length % 4u64) % 4u64 == 0u64);
     }
     have backing_length % 4u64 <= backing_length by close();
     apply(integer::uint64_subtract_to_integer(backing_length, backing_length % 4u64));
     have to_integer(backing_length) - to_integer(backing_length % 4u64) <= 22204 by {
      apply(integer::le_substitute(to_integer(backing_length - backing_length % 4u64), 22204, to_integer(backing_length) - to_integer(backing_length % 4u64), 22204));
     }
     have to_integer(bytes.len()) <= 22204 by {
      rewrite(bytes.len(), backing_length - backing_length % 4u64);
      deduce(to_integer(backing_length) - to_integer(backing_length % 4u64) <= 22204);
     }
     apply(adler_small_outer_quotient(bytes.len()));
     have (bytes.len() - bytes.len() % 4u64) / 22208u64 == 0u64 by {
      rewrite(bytes.len() % 4u64, 0u64);
      deduce(bytes.len() / 22208u64 == 0u64);
     }
     have loop(0).iter.len() == 0u64 by close();
     have remainder_chunk.len() == (bytes.len() - bytes.len() % 4u64) % 22208u64 by close();
     have remainder_chunk.as_ptr() == bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - (bytes.len() - bytes.len() % 4u64) % 22208u64) by close();
     have ((remainder_chunk.len() as u32) as i32) == old((((bytes.len() - bytes.len() % 4u64) as u32) as i32));
     have to_integer(remainder_chunk.len()) == to_integer(bytes.len() - bytes.len() % 4u64) by { rewrite(remainder_chunk.len(), (bytes.len() - bytes.len() % 4u64) % 22208u64); close(); }
     have to_integer(bytes.len() - bytes.len() % 4u64) == to_integer(bytes.len()) - to_integer(bytes.len() % 4u64);
     have remainder_chunk.len() == bytes.len() - bytes.len() % 4u64;
     have to_integer((bytes.len())) <= to_integer(2147483647u64);

     have to_integer((bytes.len() - bytes.len() % 4u64)) <= to_integer(2147483647u64);
     have to_integer(remainder_chunk.len()) <= to_integer(2147483647u64) by { rewrite(to_integer(remainder_chunk.len()), to_integer(bytes.len() - bytes.len() % 4u64)); close(); }
     have remainder_chunk.len() <= 2147483647u64;
     have remainder_chunk.as_ptr() == bytes.as_ptr() by { rewrite(remainder_chunk.as_ptr(), bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - (bytes.len() - bytes.len() % 4u64) % 22208u64)); rewrite((bytes.len() - bytes.len() % 4u64) % 22208u64, bytes.len() - bytes.len() % 4u64); apply(adler_uint64_self_subtract(bytes.len() - bytes.len() % 4u64)); close(); }
     step_until(loop(2).entry);
     have bytes.as_ptr() == old(bytes.as_ptr()) by close();
     have to_integer(bytes.len()) + to_integer(remainder.len()) <= 18446744073709551615 by close();
     apply(integer::uint64_add_to_integer(bytes.len(), remainder.len()));
     have backing_length == old(bytes.len()) by close();
     have old(bytes.len()) <= 22207u64 by close();
     apply(adler_small_tail_metadata(old(bytes.len())));
     have to_integer(remainder.len()) == to_integer(old(bytes.len()) % 4u64) by close();
     have old(bytes.len()) % 4u64 <= old(bytes.len()) by close();
     apply(integer::uint64_subtract_to_integer(old(bytes.len()), old(bytes.len()) % 4u64));
     have to_integer(bytes.len()) == to_integer(old(bytes.len())) - to_integer(old(bytes.len()) % 4u64) by close();
     have to_integer(backing_length) == to_integer(old(bytes.len())) by close();
     have to_integer(bytes.len()) + to_integer(remainder.len()) == to_integer(backing_length) by deduce(
      to_integer(remainder.len()) == to_integer(old(bytes.len()) % 4u64),
      to_integer(bytes.len()) == to_integer(old(bytes.len())) - to_integer(old(bytes.len()) % 4u64),
      to_integer(backing_length) == to_integer(old(bytes.len()))
     );
     have bytes.len() + remainder.len() == backing_length by close();
     have to_integer(bytes.len()) <= to_integer(backing_length) by {
      have 0 <= to_integer(remainder.len());
      apply(integer::add_le(to_integer(bytes.len()), to_integer(bytes.len()), 0, to_integer(remainder.len())));
      rewrite(to_integer(backing_length), to_integer(bytes.len()) + to_integer(remainder.len()));
      close();
     }
     apply(integer::uint64_le_of_to_integer_le(bytes.len(), backing_length));
     have backing_length <= 22207u64 by {
      rewrite(backing_length, old(bytes.len()));
      close();
     }
     apply(integer::uint64_le_trans(bytes.len(), backing_length, 22207u64));
     have forall (k: int32) { 0 <= k and k < ((backing_length as u32) as i32) implies bytes[k] == old(bytes[k]) } by {
      intro() {
       intro() {
        have 0 <= k by close();
        have k < old(((bytes.len() as u32) as i32)) by close();
        have bytes.as_ptr() + k == old(bytes.as_ptr()) + k by { rewrite(bytes.as_ptr(), old(bytes.as_ptr())); close(); }
        have at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) == old(bytes[k]) by close();
        have at(region(2).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(2).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(2).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(2).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(2).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(2).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(2).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(2).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)),
         at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(3).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(2).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(3).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(3).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(3).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(3).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(3).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(3).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(3).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(2).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(2).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(6).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(3).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(6).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(6).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(6).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(6).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(6).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(6).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(6).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(3).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(3).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(7).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(6).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(7).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(7).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(7).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(7).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(7).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(7).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(7).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(6).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(6).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(9).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(7).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(9).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(9).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(9).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(9).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(9).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(9).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(9).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(7).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(7).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(10).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(9).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(10).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(10).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(10).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(10).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(10).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(10).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(10).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(9).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(9).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(11).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(10).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(11).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(11).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(11).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(11).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(11).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(11).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(11).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(10).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(10).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(12).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(11).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(12).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(12).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(12).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(12).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(12).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(12).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(12).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(11).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(11).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(13).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(12).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(13).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(13).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(13).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(13).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(13).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(13).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(13).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(12).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(12).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(14).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(13).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(14).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(14).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(14).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(14).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(14).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(14).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(14).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(13).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(13).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(15).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(14).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(15).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(15).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(15).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(15).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(15).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(15).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(15).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(14).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(14).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(17).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(15).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(17).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(17).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(17).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(17).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(17).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(17).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(17).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(15).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(15).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(18).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(17).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(18).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(18).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(18).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(18).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(18).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(18).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(18).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(17).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(17).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(19).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(18).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(19).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(19).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(19).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(19).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(19).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(19).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(19).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(18).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(18).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(20).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(19).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(20).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(20).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(20).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(20).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(20).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(20).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(20).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(19).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(19).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(21).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(20).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(21).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(21).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(21).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(21).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(21).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(21).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(21).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(20).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(20).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(22).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(21).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(22).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(22).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(22).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(22).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(22).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(22).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(22).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(21).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(21).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(23).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(22).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(23).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(23).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(23).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(23).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(23).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(23).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(23).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(22).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(22).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(25).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(23).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(25).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(25).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(25).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(25).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(25).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(25).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(25).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(23).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(23).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(26).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(25).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(26).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(26).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(26).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(26).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(26).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(26).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(26).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(25).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(25).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(27).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(26).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(27).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(27).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(27).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(27).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(27).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(27).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(27).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(26).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(26).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(28).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(27).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(28).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(28).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(28).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(28).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(28).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(28).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(28).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(27).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(27).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(29).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(28).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(29).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(29).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(29).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(29).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(29).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(29).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(29).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(28).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(28).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(32).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(29).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(32).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(32).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(32).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(32).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(32).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(32).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(32).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(29).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(29).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(33).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(32).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(33).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(33).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(33).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(33).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(33).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(33).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(33).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(32).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(32).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(34).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(33).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(34).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(34).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(34).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(34).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(34).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(34).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(34).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(33).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(33).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(35).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(34).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(35).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(35).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(35).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(35).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(35).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(35).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(35).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(34).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(34).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(36).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(35).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(36).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(36).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(36).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(36).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(36).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(36).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(36).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(35).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(35).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(38).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(36).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(38).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(38).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(38).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(38).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(38).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(38).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(38).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(36).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(36).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(39).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(38).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(39).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(39).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(39).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(39).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(39).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(39).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(39).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(38).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(38).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(40).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(39).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(40).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(40).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(40).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(40).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(40).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(40).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(40).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(39).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(39).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(41).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(40).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(41).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(41).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(41).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(41).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(41).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(41).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(41).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(40).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(40).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(42).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(41).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(42).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(42).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(42).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(42).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(42).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(42).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(42).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(41).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(41).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(43).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(42).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(43).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(43).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(43).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(43).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(43).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(43).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(43).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(42).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(42).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(44).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(43).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(44).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(44).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(44).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(44).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(44).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(44).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(44).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(43).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(43).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(45).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(44).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(45).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(45).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(45).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(45).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(45).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(45).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(45).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(44).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(44).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(46).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(45).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(46).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(46).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(46).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(46).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(46).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(46).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(46).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(45).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(45).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(60).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(46).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(60).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(60).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(60).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(60).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(60).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(60).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(60).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(46).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(46).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(65).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(60).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(65).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(65).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(65).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(65).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(65).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(65).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(65).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(60).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(60).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(86).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(65).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(86).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(86).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(86).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(86).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(86).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(86).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(86).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(65).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(65).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        have at(region(87).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(86).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        have separate(region(87).footprint, at(input_bytes, memory(bytes[k]))) by close();
        have at(region(87).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(87).entry, load<uint8>(old(bytes.as_ptr()) + k)) by { close(); }
        have at(region(87).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) by deduce(
         at(region(87).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(87).entry, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(87).entry, load<uint8>(old(bytes.as_ptr()) + k)) == at(region(86).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(86).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k))
        );
        rewrite(bytes.as_ptr() + k, old(bytes.as_ptr()) + k);
        have load<uint8>(old(bytes.as_ptr()) + k) == at(region(87).exit, load<uint8>(old(bytes.as_ptr()) + k)) by close();
        deduce(
         load<uint8>(old(bytes.as_ptr()) + k) == at(region(87).exit, load<uint8>(old(bytes.as_ptr()) + k)),
         at(region(87).exit, load<uint8>(old(bytes.as_ptr()) + k)) == at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)),
         at(input_bytes, load<uint8>(old(bytes.as_ptr()) + k)) == old(bytes[k])
        );
       }
      }
     }
     have loop(2).iter.chunk_size == 4u64 by close();
     have remainder_chunk.len() % 4u64 == 0u64 by {
      rewrite(remainder_chunk.len(), bytes.len() - bytes.len() % 4u64);
      close();
     }
     have loop(2).iter.v.len() == remainder_chunk.len() - remainder_chunk.len() % 4u64 by close();
     have loop(2).iter.v.len() == bytes.len() - bytes.len() % 4u64 by {
      rewrite(loop(2).iter.v.len(), remainder_chunk.len() - remainder_chunk.len() % 4u64);
      rewrite(remainder_chunk.len() % 4u64, 0u64);
      rewrite(remainder_chunk.len(), bytes.len() - bytes.len() % 4u64);
      close();
     }
     have loop(2).iter.len() == loop(2).iter.v.len() / 4u64 by close();
     have loop(2).iter.len() == (bytes.len() - bytes.len() % 4u64) / 4u64 by {
      rewrite(loop(2).iter.len(), loop(2).iter.v.len() / 4u64);
      rewrite(loop(2).iter.v.len(), bytes.len() - bytes.len() % 4u64);
      close();
     }
     have loop(2).iter.v.as_ptr() == remainder_chunk.as_ptr() by close();
     have adler_chunk_bytes(loop(2).iter.len()) == bytes.len() - bytes.len() % 4u64 by {
      apply(adler_chunk_bytes_initial(bytes.len() - bytes.len() % 4u64));
      rewrite(loop(2).iter.len(), (bytes.len() - bytes.len() % 4u64) / 4u64);
      close();
     }
     have ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32) == old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) by { rewrite(adler_chunk_bytes(loop(2).iter.len()), bytes.len() - bytes.len() % 4u64); close(); }
     have bytes.as_ptr() == old(bytes.as_ptr());
     apply(adler_lane_initial_ceiling());
     apply(adler_lane_iterator_initial(old((((bytes.len() - bytes.len() % 4u64) as u32) as i32))));
     have adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)) == 0 by { rewrite(((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32), old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32))); close(); }
     have to_integer(a_vec.0[0]) == 0;
     have to_integer(a_vec.0[0]) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) by { rewrite(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)), 0); rewrite(adler_lane_a_ceiling(0), 65520); rewrite(to_integer(a_vec.0[0]), 0); deduce(); }
     have to_integer(b_vec.0[0]) == 0;
     have to_integer(b_vec.0[0]) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) by { rewrite(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)), 0); rewrite(adler_lane_b_ceiling(0), 65520); rewrite(to_integer(b_vec.0[0]), 0); deduce(); }
     have to_integer(a_vec.0[1]) == 0;
     have to_integer(a_vec.0[1]) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) by { rewrite(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)), 0); rewrite(adler_lane_a_ceiling(0), 65520); rewrite(to_integer(a_vec.0[1]), 0); deduce(); }
     have to_integer(b_vec.0[1]) == 0;
     have to_integer(b_vec.0[1]) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) by { rewrite(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)), 0); rewrite(adler_lane_b_ceiling(0), 65520); rewrite(to_integer(b_vec.0[1]), 0); deduce(); }
     have to_integer(a_vec.0[2]) == 0;
     have to_integer(a_vec.0[2]) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) by { rewrite(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)), 0); rewrite(adler_lane_a_ceiling(0), 65520); rewrite(to_integer(a_vec.0[2]), 0); deduce(); }
     have to_integer(b_vec.0[2]) == 0;
     have to_integer(b_vec.0[2]) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) by { rewrite(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)), 0); rewrite(adler_lane_b_ceiling(0), 65520); rewrite(to_integer(b_vec.0[2]), 0); deduce(); }
     have to_integer(a_vec.0[3]) == 0;
     have to_integer(a_vec.0[3]) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) by { rewrite(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)), 0); rewrite(adler_lane_a_ceiling(0), 65520); rewrite(to_integer(a_vec.0[3]), 0); deduce(); }
     have to_integer(b_vec.0[3]) == 0;
     have to_integer(b_vec.0[3]) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) by { rewrite(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)), 0); rewrite(adler_lane_b_ceiling(0), 65520); rewrite(to_integer(b_vec.0[3]), 0); deduce(); }
     have 0 <= ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32) by { rewrite(((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32), old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32))); close(); }
     have ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) by { rewrite(((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32), old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32))); deduce(); }
     have 0 <= ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32) and ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) by close();
     have ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32) % 4 == 0 by { rewrite(((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32), old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32))); close(); }
     have adler_chunk_bytes(loop(2).iter.len()) <= bytes.len() - bytes.len() % 4u64 by { rewrite(adler_chunk_bytes(loop(2).iter.len()), bytes.len() - bytes.len() % 4u64); close(); }
     have adler_chunk_bytes(loop(2).iter.len()) % 4u64 == 0u64 by { rewrite(adler_chunk_bytes(loop(2).iter.len()), bytes.len() - bytes.len() % 4u64); close(); }
     have (bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(loop(2).iter.len()) == 0u64 by deduce(adler_chunk_bytes(loop(2).iter.len()) == bytes.len() - bytes.len() % 4u64);
     have bytes.len() < 22208u64 by close();
     have bytes.len() == old(bytes.len() - bytes.len() % 4u64) by close();
     have 0 <= to_integer(a);
     have to_integer(a) <= 4294967295;
     have to_integer(a) <= to_integer(65520u32);
     apply(adler_spec_empty(bytes.as_ptr(), to_integer(a), 0));
     have ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)) == 0 by { rewrite(((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32), (((bytes.len() - bytes.len() % 4u64) as uint32) as int32)); close(); }
     have adler_lane_a(to_integer(a), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3])) == to_integer(a) by { reveal(adler_lane_a(to_integer(a), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]))); close(); }
     have to_integer(a) == 0 * 65521 + to_integer(a) by deduce();
     apply(adler_residue_unique(to_integer(a), 0, to_integer(a)));
     have truncating_remainder(adler_lane_a(to_integer(a), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3])), 65521) == adler_spec_a(bytes.as_ptr(), ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)), to_integer(a)) by { rewrite(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)), 0); rewrite(adler_lane_a(to_integer(a), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3])), to_integer(a)); apply(integer::equal_substitute(to_integer(a), to_integer(a), truncating_remainder(to_integer(a), 65521), adler_spec_a(bytes.as_ptr(), 0, to_integer(a)))); }
     have 0 <= to_integer(b);
     have to_integer(b) <= 4294967295;
     have to_integer(b) <= to_integer(65520u32);
     apply(adler_spec_empty(bytes.as_ptr(), to_integer(a), to_integer(b)));
     have to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) == 0 by deduce(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)) == 0);
     have adler_lane_b(to_integer(b) + to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])) == to_integer(b) + 393126 by { rewrite(to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))), 0);
      apply(adler_integer_zero_times(to_integer(a)));
      rewrite(0 * to_integer(a), 0);
      have to_integer(b) + 0 == to_integer(b) by close();
      rewrite(to_integer(b) + 0, to_integer(b));
      rewrite(to_integer(a_vec.0[1]), 0);
      rewrite(to_integer(a_vec.0[2]), 0);
      rewrite(to_integer(a_vec.0[3]), 0);
      rewrite(to_integer(b_vec.0[0]), 0);
      rewrite(to_integer(b_vec.0[1]), 0);
      rewrite(to_integer(b_vec.0[2]), 0);
      rewrite(to_integer(b_vec.0[3]), 0);
      apply(adler_initial_lane_b(to_integer(b)));
     }
     have 0 <= to_integer(b) + 393126 by deduce(0 <= to_integer(b));
     have 0 <= adler_lane_b(to_integer(b) + to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])) by { rewrite(adler_lane_b(to_integer(b) + to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])), to_integer(b) + 393126); close(); }
     have to_integer(b) + 393126 == 6 * 65521 + to_integer(b) by deduce();
     apply(adler_residue_unique(to_integer(b) + 393126, 6, to_integer(b)));
     have truncating_remainder(adler_lane_b(to_integer(b) + to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])), 65521) == adler_spec_b(bytes.as_ptr(), ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)), to_integer(a), to_integer(b)) by { rewrite(adler_lane_b(to_integer(b) + to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])), to_integer(b) + 393126); rewrite(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)), 0); apply(integer::equal_substitute(to_integer(b), to_integer(b), truncating_remainder(to_integer(b) + 393126, 65521), adler_spec_b(bytes.as_ptr(), 0, to_integer(a), to_integer(b)))); }
     have defined(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) - (((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)));
     have separate(memory((a_vec as (uint8 *))[0..16]), at(function.entry, memory(bytes[0u64..program::bytes.len()]))) by close();
     have separate(memory((b_vec as (uint8 *))[0..16]), at(function.entry, memory(bytes[0u64..program::bytes.len()]))) by close();
     loop {
      decreases iter.len();
      owns a_vec.0[0..4];
      owns b_vec.0[0..4];
      views *bytes;
      invariant bytes.len() <= 22207u64;
      invariant bytes.len() < 22208u64;
      invariant bytes.len() - bytes.len() % 4u64 <= 22204u64;
      invariant bytes.as_ptr() == old(bytes.as_ptr());
      invariant forall (k: int32) { 0 <= k and k < ((backing_length as u32) as i32) implies bytes[k] == old(bytes[k]) };
      invariant bytes.len() == old(bytes.len() - bytes.len() % 4u64);
      invariant bytes.len() % 4u64 == 0u64;
      invariant bytes.len() + remainder.len() == backing_length;
      invariant a <= 65520u32;
      invariant b <= 65520u32;
      invariant 0 <= old((((bytes.len() - bytes.len() % 4u64) as u32) as i32));
      invariant old((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) <= 22204;
      invariant old((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) % 4 == 0;
      invariant 0 <= ((adler_chunk_bytes(iter.len()) as uint32) as int32) and ((adler_chunk_bytes(iter.len()) as uint32) as int32) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32));
      invariant truncating_remainder(adler_lane_a(to_integer(a), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3])), 65521) == adler_spec_a(bytes.as_ptr(), ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)), to_integer(a));
      invariant 0 <= adler_lane_b(to_integer(b) + to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3]));
      invariant truncating_remainder(adler_lane_b(to_integer(b) + to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])), 65521) == adler_spec_b(bytes.as_ptr(), ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)), to_integer(a), to_integer(b));
      invariant iter.v.as_ptr() == bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()));
      invariant iter.chunk_size == 4u64;
      invariant ((adler_chunk_bytes(iter.len()) as uint32) as int32) % 4 == 0;
      invariant adler_chunk_bytes(iter.len()) <= bytes.len() - bytes.len() % 4u64;
      invariant adler_chunk_bytes(iter.len()) % 4u64 == 0u64;
      invariant to_integer(iter.len()) + iterations == to_integer((bytes.len() - bytes.len() % 4u64) / 4u64);
      invariant to_integer(a_vec.0[0]) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32))) and
          to_integer(b_vec.0[0]) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32))) and
          to_integer(a_vec.0[1]) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32))) and
          to_integer(b_vec.0[1]) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32))) and
          to_integer(a_vec.0[2]) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32))) and
          to_integer(b_vec.0[2]) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32))) and
          to_integer(a_vec.0[3]) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32))) and
          to_integer(b_vec.0[3]) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32)));
      maintain by {
       let lane_entry = loop(2).head;
       step(); step(); step(); step();
       have 4u64 <= loop(2).iter.v.len() by close();
       have 4 <= to_integer(loop(2).iter.v.len()) by close();
       apply(integer::positive_divisor_quotient_lower(to_integer(loop(2).iter.v.len()), 4, 1));
       apply(integer::uint64_divide_to_integer(loop(2).iter.v.len(), 4u64));
       have 1 <= to_integer(iter.len()) by close();
       have 0u64 < iter.len() by deduce(1 <= to_integer(iter.len()));
       have 0 <= iterations;
       apply(adler_remainder_chunk_step(bytes.len() - bytes.len() % 4u64, iter.len(), iterations));
       have iter.v.as_ptr() == bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len())) by close();
       have iter.chunk_size == 4u64 by close();
       apply(adler_chunk_bytes_step(iter.len()));
       apply(adler_chunk_bytes_position(bytes.len() - bytes.len() % 4u64, iter.len()));
       have to_integer(bytes.len() - bytes.len() % 4u64) <= to_integer(bytes.len());
       have to_integer(((bytes.len() - bytes.len() % 4u64) / 4u64 - iter.len()) * 4u64) < to_integer(bytes.len()) by deduce(to_integer(((bytes.len() - bytes.len() % 4u64) / 4u64 - iter.len()) * 4u64) < to_integer(bytes.len() - bytes.len() % 4u64), to_integer(bytes.len() - bytes.len() % 4u64) <= to_integer(bytes.len()));
       have to_integer(((bytes.len() - bytes.len() % 4u64) / 4u64 - iter.len()) * 4u64 + 3u64) < to_integer(bytes.len()) by deduce(to_integer(((bytes.len() - bytes.len() % 4u64) / 4u64 - iter.len()) * 4u64 + 3u64) < to_integer(bytes.len() - bytes.len() % 4u64), to_integer(bytes.len() - bytes.len() % 4u64) <= to_integer(bytes.len()));
       have 4u64 <= adler_chunk_bytes(iter.len());
       have adler_chunk_bytes(iter.len()) <= 22208u64 by deduce(adler_chunk_bytes(iter.len()) <= bytes.len() - bytes.len() % 4u64, bytes.len() - bytes.len() % 4u64 <= 22204u64);
       apply(adler_count_lane_step(adler_chunk_bytes(iter.len())));
       have exists (n: int32) { n == ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) } by { witness(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))); close(); }
       let prefix_model_count = obtain(exists (n: int32) { n == ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) });
       have truncating_remainder(adler_lane_a(to_integer(a), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3])), 65521) == adler_spec_a(bytes.as_ptr(), prefix_model_count, to_integer(a)) by { rewrite(prefix_model_count, ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))); close(); }
       have truncating_remainder(adler_lane_b(to_integer(b) + to_integer(prefix_model_count) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])), 65521) == adler_spec_b(bytes.as_ptr(), prefix_model_count, to_integer(a), to_integer(b)) by { rewrite(prefix_model_count, ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))); close(); }
       let lane_head = loop(2).head;
       have at(lane_head, truncating_remainder(adler_lane_b(to_integer(b) + to_integer(prefix_model_count) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])), 65521) == adler_spec_b(bytes.as_ptr(), prefix_model_count, to_integer(a), to_integer(b))) by close();
       have at(lane_head, truncating_remainder(adler_lane_a(to_integer(a), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3])), 65521) == adler_spec_a(bytes.as_ptr(), prefix_model_count, to_integer(a))) by close();
       have at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) % 4 == 0;
       have at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32));
       have 4 <= at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32));
       have 0 <= at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32));
       have old((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) <= 22208 by { apply(integer::int32_le_trans(old((((bytes.len() - bytes.len() % 4u64) as u32) as i32)), 22204, 22208)); }
       have 4u64 <= at(lane_head, adler_chunk_bytes(iter.len()));
       have at(lane_head, adler_chunk_bytes(iter.len())) <= bytes.len() - bytes.len() % 4u64;
       have bytes.len() - bytes.len() % 4u64 <= bytes.len();
       have (bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len())) <= bytes.len() by deduce(at(lane_head, adler_chunk_bytes(iter.len())) <= bytes.len() - bytes.len() % 4u64, bytes.len() - bytes.len() % 4u64 <= bytes.len());
       have 4u64 <= bytes.len() - ((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len()))) by deduce(4u64 <= at(lane_head, adler_chunk_bytes(iter.len())), at(lane_head, adler_chunk_bytes(iter.len())) <= bytes.len() - bytes.len() % 4u64, bytes.len() - bytes.len() % 4u64 <= bytes.len());
       have 0 <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) - at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) by deduce(0 <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= 22204, 0 <= at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)));
       have (old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) - at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32))) + 4 <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) by deduce(0 <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= 22204, 4 <= at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)));
       step_until(loop(2).statement(0).entry);
       have byte_vec.len() == 4u64;
       have byte_vec.as_ptr() == bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len())));
       have loop(2).iter.v.as_ptr() == byte_vec.as_ptr() + 4u64 by close();
       have 4u64 <= at(lane_head, iter.v.len()) by close();
       have iter.v.len() == at(lane_head, iter.v.len()) - 4u64 by close();
       apply(integer::uint64_subtract_to_integer(at(lane_head, iter.v.len()), 4u64));
       have to_integer(iter.v.len()) + 4 * 1 == to_integer(at(lane_head, iter.v.len())) by {
        rewrite(iter.v.len(), at(lane_head, iter.v.len()) - 4u64);
        rewrite(to_integer(at(lane_head, iter.v.len()) - 4u64), to_integer(at(lane_head, iter.v.len())) - 4);
        close();
       }
       apply(integer::nonnegative_quotient_shift(to_integer(iter.v.len()), 4, 1));
       apply(integer::uint64_divide_to_integer(iter.v.len(), 4u64));
       apply(integer::uint64_divide_to_integer(at(lane_head, iter.v.len()), 4u64));
       have to_integer(at(lane_head, iter.len())) == to_integer(iter.len()) + 1 by {
        rewrite(to_integer(at(lane_head, iter.v.len()) / 4u64), truncating_quotient(to_integer(at(lane_head, iter.v.len())), 4));
        rewrite(to_integer(iter.v.len() / 4u64), truncating_quotient(to_integer(iter.v.len()), 4));
        rewrite(to_integer(at(lane_head, iter.v.len())), to_integer(iter.v.len()) + 4 * 1);
        close();
       }
       have 1u64 <= at(lane_head, iter.len()) by close();
       apply(integer::uint64_subtract_to_integer(at(lane_head, iter.len()), 1u64));
       have iter.len() == at(lane_head, iter.len()) - 1u64 by deduce(
        to_integer(at(lane_head, iter.len())) == to_integer(iter.len()) + 1,
        to_integer(at(lane_head, iter.len()) - 1u64) == to_integer(at(lane_head, iter.len())) - 1
       );
       have 0u64 < at(lane_head, iter.len());
       have at(lane_head, iter.len()) <= 5551u64;
       have to_integer(iter.len()) == to_integer(at(lane_head, iter.len())) - 1;
       apply(adler_chunk_bytes_next(at(lane_head, iter.len()), iter.len()));
       have adler_chunk_bytes(iter.len()) == at(lane_head, adler_chunk_bytes(iter.len())) - 4u64;
       have at(lane_head, adler_chunk_bytes(iter.len())) <= 22208u64;
       have at(lane_head, adler_chunk_bytes(iter.len())) <= 2147483647u64 by { apply(integer::uint64_le_trans(at(lane_head, adler_chunk_bytes(iter.len())), 22208u64, 2147483647u64)); }
       have adler_chunk_bytes(iter.len()) <= 2147483647u64 by deduce(adler_chunk_bytes(iter.len()) == at(lane_head, adler_chunk_bytes(iter.len())) - 4u64, at(lane_head, adler_chunk_bytes(iter.len())) <= 22208u64);
       apply(adler_index_observation(at(lane_head, adler_chunk_bytes(iter.len()))));
       apply(adler_index_observation(adler_chunk_bytes(iter.len())));
       apply(adler_count_nonincreasing(at(lane_head, adler_chunk_bytes(iter.len())), adler_chunk_bytes(iter.len()), 4u64));
       apply(integer::uint64_le_of_to_integer_le(adler_chunk_bytes(iter.len()), at(lane_head, adler_chunk_bytes(iter.len()))));
       apply(adler_signed_count_decrease(at(lane_head, adler_chunk_bytes(iter.len())), adler_chunk_bytes(iter.len()), 4u64));
       have defined(at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) by close();
       apply(integer::int32_subtract_to_integer(at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), 4));
       have ((adler_chunk_bytes(iter.len()) as uint32) as int32) == at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4 by deduce(
        to_integer(((adler_chunk_bytes(iter.len()) as uint32) as int32)) == to_integer(at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32))) - 4,
        to_integer(at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) == to_integer(at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32))) - 4
       );
       apply(adler_signed_small_prefix(bytes.len()));
       apply(adler_small_signed_tail(bytes.len()));
       apply(adler_signed_partition_identity(bytes.len()));
       have (((bytes.len() - bytes.len() % 4u64) as u32) as i32) == old((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) by {
        rewrite(bytes.len() % 4u64, 0u64);
        have bytes.len() - 0u64 == bytes.len() by close();
        rewrite(bytes.len() - 0u64, bytes.len());
        rewrite(bytes.len(), old(bytes.len() - bytes.len() % 4u64));
        close();
       }
       apply(adler_small_prefix_within_full(bytes.len()));
       have 0 <= ((bytes.len() as u32) as i32) by close();
       have ((bytes.len() as u32) as i32) <= 22207 by close();
       have old((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) <= ((bytes.len() as u32) as i32) by deduce((((bytes.len() - bytes.len() % 4u64) as u32) as i32) == old((((bytes.len() - bytes.len() % 4u64) as u32) as i32)), (((bytes.len() - bytes.len() % 4u64) as u32) as i32) <= ((bytes.len() as u32) as i32));
       have adler_chunk_bytes(iter.len()) <= (bytes.len() - bytes.len() % 4u64) by deduce(adler_chunk_bytes(iter.len()) == at(lane_head, adler_chunk_bytes(iter.len())) - 4u64, 4u64 <= at(lane_head, adler_chunk_bytes(iter.len())), at(lane_head, adler_chunk_bytes(iter.len())) <= (bytes.len() - bytes.len() % 4u64));
       have 4u64 <= (bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) by deduce(adler_chunk_bytes(iter.len()) == at(lane_head, adler_chunk_bytes(iter.len())) - 4u64, 4u64 <= at(lane_head, adler_chunk_bytes(iter.len())), at(lane_head, adler_chunk_bytes(iter.len())) <= (bytes.len() - bytes.len() % 4u64));
       have (bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len())) == (bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64 by deduce(adler_chunk_bytes(iter.len()) == at(lane_head, adler_chunk_bytes(iter.len())) - 4u64, 4u64 <= at(lane_head, adler_chunk_bytes(iter.len())), at(lane_head, adler_chunk_bytes(iter.len())) <= (bytes.len() - bytes.len() % 4u64));
       have byte_vec.as_ptr() == bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64) by { rewrite(byte_vec.as_ptr(), bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len())))); rewrite((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len())), (bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64); close(); }
       have 0 <= ((adler_chunk_bytes(iter.len()) as uint32) as int32) by deduce(((adler_chunk_bytes(iter.len()) as uint32) as int32) == at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4, 4 <= at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= 22204);
       have ((adler_chunk_bytes(iter.len()) as uint32) as int32) <= (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) by deduce(((adler_chunk_bytes(iter.len()) as uint32) as int32) == at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4, 4 <= at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= 22204, (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) == old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)));
       have 4 <= (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32) by deduce(((adler_chunk_bytes(iter.len()) as uint32) as int32) == at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4, 4 <= at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= 22204, (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) == old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)));
       have (((bytes.len() - bytes.len() % 4u64) as u32) as i32) <= 22204 by deduce((((bytes.len() - bytes.len() % 4u64) as u32) as i32) == old((((bytes.len() - bytes.len() % 4u64) as u32) as i32)), old((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) <= 22204);
       step_until(statement(10).statement(0).call(0).entry);
       let { result: loaded_lanes } = step();
       let from_call = statement(10).statement(0).call(0).entry;
       have load<uint32>(loaded_lanes) == (byte_vec[0] as u32) by close();
       have load<uint32>(byte_offset(loaded_lanes, 4)) == (byte_vec[1] as u32) by close();
       have load<uint32>(byte_offset(loaded_lanes, 8)) == (byte_vec[2] as u32) by close();
       have load<uint32>(byte_offset(loaded_lanes, 12)) == (byte_vec[3] as u32) by close();
       have byte_vec[0] == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[0] by {
        apply(adler_equal_byte_read(byte_vec.as_ptr(), bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64), 0));
       }
       have byte_vec[1] == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[1] by {
        apply(adler_equal_byte_read(byte_vec.as_ptr(), bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64), 1));
       }
       have byte_vec[2] == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[2] by {
        apply(adler_equal_byte_read(byte_vec.as_ptr(), bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64), 2));
       }
       have byte_vec[3] == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[3] by {
        apply(adler_equal_byte_read(byte_vec.as_ptr(), bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64), 3));
       }
       step_until(loop(2).statement(1).entry);
       let vector_a = loop(2).statement(1).entry;
       have at(vector_a, b_vec.0[0]) == at(lane_head, b_vec.0[0]) by close();
       have at(vector_a, b_vec.0[1]) == at(lane_head, b_vec.0[1]) by close();
       have at(vector_a, b_vec.0[2]) == at(lane_head, b_vec.0[2]) by close();
       have at(vector_a, b_vec.0[3]) == at(lane_head, b_vec.0[3]) by close();
       have at(vector_a, a_vec.0[0]) == at(lane_head, a_vec.0[0]) by close();
       have at(vector_a, a_vec.0[1]) == at(lane_head, a_vec.0[1]) by close();
       have at(vector_a, a_vec.0[2]) == at(lane_head, a_vec.0[2]) by close();
       have at(vector_a, a_vec.0[3]) == at(lane_head, a_vec.0[3]) by close();
       have val.0[0] == at(from_call, (byte_vec[0] as u32)) by close();
       have val.0[1] == at(from_call, (byte_vec[1] as u32)) by close();
       have val.0[2] == at(from_call, (byte_vec[2] as u32)) by close();
       have val.0[3] == at(from_call, (byte_vec[3] as u32)) by close();
       have byte_vec[0] == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[0] by {
        apply(adler_equal_byte_read(byte_vec.as_ptr(), bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64), 0));
       }
       have byte_vec[1] == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[1] by {
        apply(adler_equal_byte_read(byte_vec.as_ptr(), bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64), 1));
       }
       have byte_vec[2] == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[2] by {
        apply(adler_equal_byte_read(byte_vec.as_ptr(), bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64), 2));
       }
       have byte_vec[3] == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[3] by {
        apply(adler_equal_byte_read(byte_vec.as_ptr(), bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64), 3));
       }
       have at(vector_a, val.0[0]) == at(vector_a, (byte_vec[0] as u32)) by deduce(val.0[0] == at(from_call, (byte_vec[0] as u32)), at(from_call, byte_vec[0]) == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[0], byte_vec[0] == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[0]);
       apply(adler_helper_byte_observation(at(vector_a, byte_vec[0])));
       have to_integer(at(vector_a, val.0[0])) == at(vector_a, to_integer((byte_vec[0] as i32))) by {
        rewrite(at(vector_a, val.0[0]), at(vector_a, (byte_vec[0] as u32)));
        deduce(at(vector_a, to_integer((byte_vec[0] as u32))) == at(vector_a, to_integer((byte_vec[0] as i32))));
       }
       have at(vector_a, val.0[1]) == at(vector_a, (byte_vec[1] as u32)) by deduce(val.0[1] == at(from_call, (byte_vec[1] as u32)), at(from_call, byte_vec[1]) == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[1], byte_vec[1] == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[1]);
       apply(adler_helper_byte_observation(at(vector_a, byte_vec[1])));
       have to_integer(at(vector_a, val.0[1])) == at(vector_a, to_integer((byte_vec[1] as i32))) by {
        rewrite(at(vector_a, val.0[1]), at(vector_a, (byte_vec[1] as u32)));
        deduce(at(vector_a, to_integer((byte_vec[1] as u32))) == at(vector_a, to_integer((byte_vec[1] as i32))));
       }
       have at(vector_a, val.0[2]) == at(vector_a, (byte_vec[2] as u32)) by deduce(val.0[2] == at(from_call, (byte_vec[2] as u32)), at(from_call, byte_vec[2]) == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[2], byte_vec[2] == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[2]);
       apply(adler_helper_byte_observation(at(vector_a, byte_vec[2])));
       have to_integer(at(vector_a, val.0[2])) == at(vector_a, to_integer((byte_vec[2] as i32))) by {
        rewrite(at(vector_a, val.0[2]), at(vector_a, (byte_vec[2] as u32)));
        deduce(at(vector_a, to_integer((byte_vec[2] as u32))) == at(vector_a, to_integer((byte_vec[2] as i32))));
       }
       have at(vector_a, val.0[3]) == at(vector_a, (byte_vec[3] as u32)) by deduce(val.0[3] == at(from_call, (byte_vec[3] as u32)), at(from_call, byte_vec[3]) == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[3], byte_vec[3] == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[3]);
       apply(adler_helper_byte_observation(at(vector_a, byte_vec[3])));
       have to_integer(at(vector_a, val.0[3])) == at(vector_a, to_integer((byte_vec[3] as i32))) by {
        rewrite(at(vector_a, val.0[3]), at(vector_a, (byte_vec[3] as u32)));
        deduce(at(vector_a, to_integer((byte_vec[3] as u32))) == at(vector_a, to_integer((byte_vec[3] as i32))));
       }
       have to_integer(bytes.len() - bytes.len() % 4u64) == to_integer(bytes.len()) - to_integer(bytes.len() % 4u64);
       have to_integer(adler_chunk_bytes(iter.len())) <= to_integer(bytes.len() - bytes.len() % 4u64) by deduce(adler_chunk_bytes(iter.len()) <= (bytes.len() - bytes.len() % 4u64), to_integer(bytes.len() - bytes.len() % 4u64) == to_integer(bytes.len()) - to_integer(bytes.len() % 4u64));
       apply(integer::uint64_subtract_to_integer(bytes.len() - bytes.len() % 4u64, adler_chunk_bytes(iter.len())));
       have to_integer(4u64) <= to_integer((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len())) by deduce(4u64 <= (bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()), to_integer(bytes.len() - bytes.len() % 4u64) == to_integer(bytes.len()) - to_integer(bytes.len() % 4u64), to_integer((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len())) == to_integer(bytes.len() - bytes.len() % 4u64) - to_integer(adler_chunk_bytes(iter.len())));
       have to_integer(bytes.len() - bytes.len() % 4u64) <= to_integer(22204u64) by deduce(bytes.len() - bytes.len() % 4u64 <= 22204u64, to_integer(bytes.len() - bytes.len() % 4u64) == to_integer(bytes.len()) - to_integer(bytes.len() % 4u64));
       apply(adler_count_previous_chunk_byte_observation(bytes.as_ptr(), (bytes.len() - bytes.len() % 4u64), adler_chunk_bytes(iter.len()), 0));
       have at(vector_a, byte_vec[0]) == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[0] by deduce(byte_vec[0] == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[0]);
       have at(vector_a, to_integer((byte_vec[0] as int32))) == to_integer(((bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[0] as int32)) by { rewrite(at(vector_a, byte_vec[0]), (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[0]); close(); }
       have to_integer(at(vector_a, val.0[0])) == to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 0] as int32)) by deduce(to_integer(at(vector_a, val.0[0])) == at(vector_a, to_integer((byte_vec[0] as int32))), at(vector_a, to_integer((byte_vec[0] as int32))) == to_integer(((bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[0] as int32)), to_integer(((bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[0] as int32)) == to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 0] as int32)));
       apply(adler_count_previous_chunk_byte_observation(bytes.as_ptr(), (bytes.len() - bytes.len() % 4u64), adler_chunk_bytes(iter.len()), 1));
       have at(vector_a, byte_vec[1]) == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[1] by deduce(byte_vec[1] == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[1]);
       have at(vector_a, to_integer((byte_vec[1] as int32))) == to_integer(((bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[1] as int32)) by { rewrite(at(vector_a, byte_vec[1]), (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[1]); close(); }
       have to_integer(at(vector_a, val.0[1])) == to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 1] as int32)) by deduce(to_integer(at(vector_a, val.0[1])) == at(vector_a, to_integer((byte_vec[1] as int32))), at(vector_a, to_integer((byte_vec[1] as int32))) == to_integer(((bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[1] as int32)), to_integer(((bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[1] as int32)) == to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 1] as int32)));
       apply(adler_count_previous_chunk_byte_observation(bytes.as_ptr(), (bytes.len() - bytes.len() % 4u64), adler_chunk_bytes(iter.len()), 2));
       have at(vector_a, byte_vec[2]) == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[2] by deduce(byte_vec[2] == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[2]);
       have at(vector_a, to_integer((byte_vec[2] as int32))) == to_integer(((bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[2] as int32)) by { rewrite(at(vector_a, byte_vec[2]), (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[2]); close(); }
       have to_integer(at(vector_a, val.0[2])) == to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 2] as int32)) by deduce(to_integer(at(vector_a, val.0[2])) == at(vector_a, to_integer((byte_vec[2] as int32))), at(vector_a, to_integer((byte_vec[2] as int32))) == to_integer(((bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[2] as int32)), to_integer(((bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[2] as int32)) == to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 2] as int32)));
       apply(adler_count_previous_chunk_byte_observation(bytes.as_ptr(), (bytes.len() - bytes.len() % 4u64), adler_chunk_bytes(iter.len()), 3));
       have at(vector_a, byte_vec[3]) == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[3] by deduce(byte_vec[3] == (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[3]);
       have at(vector_a, to_integer((byte_vec[3] as int32))) == to_integer(((bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[3] as int32)) by { rewrite(at(vector_a, byte_vec[3]), (bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[3]); close(); }
       have to_integer(at(vector_a, val.0[3])) == to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 3] as int32)) by deduce(to_integer(at(vector_a, val.0[3])) == at(vector_a, to_integer((byte_vec[3] as int32))), at(vector_a, to_integer((byte_vec[3] as int32))) == to_integer(((bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[3] as int32)), to_integer(((bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) - 4u64))[3] as int32)) == to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 3] as int32)));
       have 0 <= to_integer((at(vector_a, a_vec.0[0])));
       have to_integer((at(vector_a, a_vec.0[0]))) <= 4294967295;
       have 0 <= to_integer((at(vector_a, b_vec.0[0])));
       have to_integer((at(vector_a, b_vec.0[0]))) <= 4294967295;
       have 0 <= to_integer((at(vector_a, val.0[0])));
       have to_integer((at(vector_a, val.0[0]))) <= 4294967295;
       have 0 <= to_integer(at(vector_a, a_vec.0[0]));
       have 0 <= to_integer(at(vector_a, b_vec.0[0]));
       have to_integer(at(vector_a, a_vec.0[0])) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32))));
       have to_integer(at(vector_a, b_vec.0[0])) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32))));
       have 0 <= to_integer(at(vector_a, val.0[0]));
       have to_integer(at(vector_a, val.0[0])) <= 255;
       apply(adler_lane_iterator_add_contracts(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(vector_a, a_vec.0[0]), at(vector_a, b_vec.0[0]), at(vector_a, val.0[0])));
       apply(adler_lane_iterator_native_preservation(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(vector_a, a_vec.0[0]), at(vector_a, b_vec.0[0]), at(vector_a, val.0[0])));
       have 0 <= to_integer((at(vector_a, a_vec.0[1])));
       have to_integer((at(vector_a, a_vec.0[1]))) <= 4294967295;
       have 0 <= to_integer((at(vector_a, b_vec.0[1])));
       have to_integer((at(vector_a, b_vec.0[1]))) <= 4294967295;
       have 0 <= to_integer((at(vector_a, val.0[1])));
       have to_integer((at(vector_a, val.0[1]))) <= 4294967295;
       have 0 <= to_integer(at(vector_a, a_vec.0[1]));
       have 0 <= to_integer(at(vector_a, b_vec.0[1]));
       have to_integer(at(vector_a, a_vec.0[1])) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32))));
       have to_integer(at(vector_a, b_vec.0[1])) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32))));
       have 0 <= to_integer(at(vector_a, val.0[1]));
       have to_integer(at(vector_a, val.0[1])) <= 255;
       apply(adler_lane_iterator_add_contracts(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(vector_a, a_vec.0[1]), at(vector_a, b_vec.0[1]), at(vector_a, val.0[1])));
       apply(adler_lane_iterator_native_preservation(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(vector_a, a_vec.0[1]), at(vector_a, b_vec.0[1]), at(vector_a, val.0[1])));
       have 0 <= to_integer((at(vector_a, a_vec.0[2])));
       have to_integer((at(vector_a, a_vec.0[2]))) <= 4294967295;
       have 0 <= to_integer((at(vector_a, b_vec.0[2])));
       have to_integer((at(vector_a, b_vec.0[2]))) <= 4294967295;
       have 0 <= to_integer((at(vector_a, val.0[2])));
       have to_integer((at(vector_a, val.0[2]))) <= 4294967295;
       have 0 <= to_integer(at(vector_a, a_vec.0[2]));
       have 0 <= to_integer(at(vector_a, b_vec.0[2]));
       have to_integer(at(vector_a, a_vec.0[2])) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32))));
       have to_integer(at(vector_a, b_vec.0[2])) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32))));
       have 0 <= to_integer(at(vector_a, val.0[2]));
       have to_integer(at(vector_a, val.0[2])) <= 255;
       apply(adler_lane_iterator_add_contracts(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(vector_a, a_vec.0[2]), at(vector_a, b_vec.0[2]), at(vector_a, val.0[2])));
       apply(adler_lane_iterator_native_preservation(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(vector_a, a_vec.0[2]), at(vector_a, b_vec.0[2]), at(vector_a, val.0[2])));
       have 0 <= to_integer((at(vector_a, a_vec.0[3])));
       have to_integer((at(vector_a, a_vec.0[3]))) <= 4294967295;
       have 0 <= to_integer((at(vector_a, b_vec.0[3])));
       have to_integer((at(vector_a, b_vec.0[3]))) <= 4294967295;
       have 0 <= to_integer((at(vector_a, val.0[3])));
       have to_integer((at(vector_a, val.0[3]))) <= 4294967295;
       have 0 <= to_integer(at(vector_a, a_vec.0[3]));
       have 0 <= to_integer(at(vector_a, b_vec.0[3]));
       have to_integer(at(vector_a, a_vec.0[3])) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32))));
       have to_integer(at(vector_a, b_vec.0[3])) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32))));
       have 0 <= to_integer(at(vector_a, val.0[3]));
       have to_integer(at(vector_a, val.0[3])) <= 255;
       apply(adler_lane_iterator_add_contracts(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(vector_a, a_vec.0[3]), at(vector_a, b_vec.0[3]), at(vector_a, val.0[3])));
       apply(adler_lane_iterator_native_preservation(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(vector_a, a_vec.0[3]), at(vector_a, b_vec.0[3]), at(vector_a, val.0[3])));
       step_until(loop(2).statement(2).entry);
       have a_vec.0[0] == at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0]);
       have b_vec.0[0] == at(vector_a, b_vec.0[0]);
       have to_integer(b_vec.0[0]) == to_integer(at(vector_a, b_vec.0[0])) by deduce(b_vec.0[0] == at(vector_a, b_vec.0[0]));
       have to_integer(a_vec.0[0]) == to_integer(at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0])) by {
        apply(adler_stored_sum(a_vec.0[0], at(vector_a, a_vec.0[0]), at(vector_a, val.0[0])));
       }
       have to_integer(b_vec.0[0]) + to_integer(a_vec.0[0]) <= 4294967295 by {
        apply(integer::equal_add(to_integer(b_vec.0[0]), to_integer(at(vector_a, b_vec.0[0])), to_integer(a_vec.0[0]), to_integer(at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0]))));
        apply(integer::le_substitute(to_integer(at(vector_a, b_vec.0[0])) + to_integer(at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0])), 4294967295, to_integer(b_vec.0[0]) + to_integer(a_vec.0[0]), 4294967295));
       }
       have a_vec.0[1] == at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1]);
       have b_vec.0[1] == at(vector_a, b_vec.0[1]);
       have to_integer(b_vec.0[1]) == to_integer(at(vector_a, b_vec.0[1])) by deduce(b_vec.0[1] == at(vector_a, b_vec.0[1]));
       have to_integer(a_vec.0[1]) == to_integer(at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1])) by {
        apply(adler_stored_sum(a_vec.0[1], at(vector_a, a_vec.0[1]), at(vector_a, val.0[1])));
       }
       have to_integer(b_vec.0[1]) + to_integer(a_vec.0[1]) <= 4294967295 by {
        apply(integer::equal_add(to_integer(b_vec.0[1]), to_integer(at(vector_a, b_vec.0[1])), to_integer(a_vec.0[1]), to_integer(at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1]))));
        apply(integer::le_substitute(to_integer(at(vector_a, b_vec.0[1])) + to_integer(at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1])), 4294967295, to_integer(b_vec.0[1]) + to_integer(a_vec.0[1]), 4294967295));
       }
       have a_vec.0[2] == at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2]);
       have b_vec.0[2] == at(vector_a, b_vec.0[2]);
       have to_integer(b_vec.0[2]) == to_integer(at(vector_a, b_vec.0[2])) by deduce(b_vec.0[2] == at(vector_a, b_vec.0[2]));
       have to_integer(a_vec.0[2]) == to_integer(at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2])) by {
        apply(adler_stored_sum(a_vec.0[2], at(vector_a, a_vec.0[2]), at(vector_a, val.0[2])));
       }
       have to_integer(b_vec.0[2]) + to_integer(a_vec.0[2]) <= 4294967295 by {
        apply(integer::equal_add(to_integer(b_vec.0[2]), to_integer(at(vector_a, b_vec.0[2])), to_integer(a_vec.0[2]), to_integer(at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2]))));
        apply(integer::le_substitute(to_integer(at(vector_a, b_vec.0[2])) + to_integer(at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2])), 4294967295, to_integer(b_vec.0[2]) + to_integer(a_vec.0[2]), 4294967295));
       }
       have a_vec.0[3] == at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3]);
       have b_vec.0[3] == at(vector_a, b_vec.0[3]);
       have to_integer(b_vec.0[3]) == to_integer(at(vector_a, b_vec.0[3])) by deduce(b_vec.0[3] == at(vector_a, b_vec.0[3]));
       have to_integer(a_vec.0[3]) == to_integer(at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3])) by {
        apply(adler_stored_sum(a_vec.0[3], at(vector_a, a_vec.0[3]), at(vector_a, val.0[3])));
       }
       have to_integer(b_vec.0[3]) + to_integer(a_vec.0[3]) <= 4294967295 by {
        apply(integer::equal_add(to_integer(b_vec.0[3]), to_integer(at(vector_a, b_vec.0[3])), to_integer(a_vec.0[3]), to_integer(at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3]))));
        apply(integer::le_substitute(to_integer(at(vector_a, b_vec.0[3])) + to_integer(at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3])), 4294967295, to_integer(b_vec.0[3]) + to_integer(a_vec.0[3]), 4294967295));
       }
       let vector_b = loop(2).statement(2).entry;
       step_until(loop.back_edge);
       have a_vec.0[0] == at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0]);
       have b_vec.0[0] == at(vector_a, b_vec.0[0]) + (at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0]));
       have to_integer(a_vec.0[0]) == to_integer(at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0])) by {
        apply(adler_stored_sum(a_vec.0[0], at(vector_a, a_vec.0[0]), at(vector_a, val.0[0])));
       }
       have adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32))) == adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) by {
        rewrite(((adler_chunk_bytes(iter.len()) as uint32) as int32), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4);
        close();
       }
       have to_integer(a_vec.0[0]) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32))) by {
        apply(integer::le_substitute(to_integer(at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0])), adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)), to_integer(a_vec.0[0]), adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32)))));
       }
       have to_integer(b_vec.0[0]) == to_integer(at(vector_a, b_vec.0[0]) + (at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0]))) by {
        apply(adler_stored_sum(b_vec.0[0], at(vector_a, b_vec.0[0]), (at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0]))));
       }
       have adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32))) == adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) by {
        rewrite(((adler_chunk_bytes(iter.len()) as uint32) as int32), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4);
        close();
       }
       have to_integer(b_vec.0[0]) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32))) by {
        apply(integer::le_substitute(to_integer(at(vector_a, b_vec.0[0]) + (at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0]))), adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)), to_integer(b_vec.0[0]), adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32)))));
       }
       have a_vec.0[1] == at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1]);
       have b_vec.0[1] == at(vector_a, b_vec.0[1]) + (at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1]));
       have to_integer(a_vec.0[1]) == to_integer(at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1])) by {
        apply(adler_stored_sum(a_vec.0[1], at(vector_a, a_vec.0[1]), at(vector_a, val.0[1])));
       }
       have to_integer(a_vec.0[1]) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32))) by {
        apply(integer::le_substitute(to_integer(at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1])), adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)), to_integer(a_vec.0[1]), adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32)))));
       }
       have to_integer(b_vec.0[1]) == to_integer(at(vector_a, b_vec.0[1]) + (at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1]))) by {
        apply(adler_stored_sum(b_vec.0[1], at(vector_a, b_vec.0[1]), (at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1]))));
       }
       have to_integer(b_vec.0[1]) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32))) by {
        apply(integer::le_substitute(to_integer(at(vector_a, b_vec.0[1]) + (at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1]))), adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)), to_integer(b_vec.0[1]), adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32)))));
       }
       have a_vec.0[2] == at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2]);
       have b_vec.0[2] == at(vector_a, b_vec.0[2]) + (at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2]));
       have to_integer(a_vec.0[2]) == to_integer(at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2])) by {
        apply(adler_stored_sum(a_vec.0[2], at(vector_a, a_vec.0[2]), at(vector_a, val.0[2])));
       }
       have to_integer(a_vec.0[2]) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32))) by {
        apply(integer::le_substitute(to_integer(at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2])), adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)), to_integer(a_vec.0[2]), adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32)))));
       }
       have to_integer(b_vec.0[2]) == to_integer(at(vector_a, b_vec.0[2]) + (at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2]))) by {
        apply(adler_stored_sum(b_vec.0[2], at(vector_a, b_vec.0[2]), (at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2]))));
       }
       have to_integer(b_vec.0[2]) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32))) by {
        apply(integer::le_substitute(to_integer(at(vector_a, b_vec.0[2]) + (at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2]))), adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)), to_integer(b_vec.0[2]), adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32)))));
       }
       have a_vec.0[3] == at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3]);
       have b_vec.0[3] == at(vector_a, b_vec.0[3]) + (at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3]));
       have to_integer(a_vec.0[3]) == to_integer(at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3])) by {
        apply(adler_stored_sum(a_vec.0[3], at(vector_a, a_vec.0[3]), at(vector_a, val.0[3])));
       }
       have to_integer(a_vec.0[3]) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32))) by {
        apply(integer::le_substitute(to_integer(at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3])), adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)), to_integer(a_vec.0[3]), adler_lane_a_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32)))));
       }
       have to_integer(b_vec.0[3]) == to_integer(at(vector_a, b_vec.0[3]) + (at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3]))) by {
        apply(adler_stored_sum(b_vec.0[3], at(vector_a, b_vec.0[3]), (at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3]))));
       }
       have to_integer(b_vec.0[3]) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32))) by {
        apply(integer::le_substitute(to_integer(at(vector_a, b_vec.0[3]) + (at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3]))), adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)), to_integer(b_vec.0[3]), adler_lane_b_ceiling(adler_lane_vectors_consumed(old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), ((adler_chunk_bytes(iter.len()) as uint32) as int32)))));
       }
       have 0 <= ((adler_chunk_bytes(iter.len()) as uint32) as int32) by deduce(((adler_chunk_bytes(iter.len()) as uint32) as int32) == at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4, 4 <= at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)));
       have ((adler_chunk_bytes(iter.len()) as uint32) as int32) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) by deduce(((adler_chunk_bytes(iter.len()) as uint32) as int32) == at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4, 4 <= at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= 22204);
       have 0 <= ((adler_chunk_bytes(iter.len()) as uint32) as int32) and ((adler_chunk_bytes(iter.len()) as uint32) as int32) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) by close();
       have to_integer(iter.len()) <= to_integer(at(lane_head, iter.len())) by deduce(
        to_integer(iter.len()) == to_integer(at(lane_head, iter.len())) - 1
       );
       apply(integer::uint64_le_of_to_integer_le(iter.len(), at(lane_head, iter.len())));
       apply(integer::uint64_le_trans(iter.len(), at(lane_head, iter.len()), 5551u64));
       apply(adler_chunk_bytes_value(iter.len()));
       have to_integer(((adler_chunk_bytes(iter.len()) as uint32) as int32)) == to_integer(iter.len()) * 4 by {
        rewrite(to_integer(((adler_chunk_bytes(iter.len()) as uint32) as int32)), to_integer(adler_chunk_bytes(iter.len())));
        close();
       }
       apply(adler_int32_multiple_of_four(((adler_chunk_bytes(iter.len()) as uint32) as int32), to_integer(iter.len())));
       have at(lane_head, adler_chunk_bytes(iter.len())) <= bytes.len() - bytes.len() % 4u64 by close();
       apply(integer::uint64_subtract_to_integer(at(lane_head, adler_chunk_bytes(iter.len())), 4u64));
       have to_integer(adler_chunk_bytes(iter.len())) == to_integer(at(lane_head, adler_chunk_bytes(iter.len()))) - 4 by {
        rewrite(adler_chunk_bytes(iter.len()), at(lane_head, adler_chunk_bytes(iter.len())) - 4u64);
        close();
       }
       have to_integer(at(lane_head, adler_chunk_bytes(iter.len()))) <= to_integer(bytes.len() - bytes.len() % 4u64) by close();
       have to_integer(adler_chunk_bytes(iter.len())) <= to_integer(bytes.len() - bytes.len() % 4u64) by {
        apply(integer::subtract_le(to_integer(at(lane_head, adler_chunk_bytes(iter.len()))), to_integer(bytes.len() - bytes.len() % 4u64), 4, 0));
        close();
       }
       apply(integer::uint64_le_of_to_integer_le(adler_chunk_bytes(iter.len()), bytes.len() - bytes.len() % 4u64));
       apply(integer::uint64_subtract_to_integer(bytes.len() - bytes.len() % 4u64, at(lane_head, adler_chunk_bytes(iter.len()))));
       have to_integer(bytes.len() - bytes.len() % 4u64) <= 22207 by close();
       have to_integer((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len()))) <= 22207 by {
        rewrite(to_integer((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len()))), to_integer(bytes.len() - bytes.len() % 4u64) - to_integer(at(lane_head, adler_chunk_bytes(iter.len()))));
        apply(integer::subtract_le(to_integer(bytes.len() - bytes.len() % 4u64), 22207, to_integer(at(lane_head, adler_chunk_bytes(iter.len()))), 0));
        close();
       }
       have to_integer((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len()))) + 4 <= 18446744073709551615 by close();
       apply(integer::uint64_add_to_integer((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len())), 4u64));
       apply(integer::uint64_subtract_to_integer(bytes.len() - bytes.len() % 4u64, adler_chunk_bytes(iter.len())));
       have (bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) == ((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len()))) + 4u64 by {
        have to_integer((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len())) == to_integer(((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len()))) + 4u64) by {
         rewrite(to_integer((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len())), to_integer(bytes.len() - bytes.len() % 4u64) - to_integer(adler_chunk_bytes(iter.len())));
         rewrite(to_integer(adler_chunk_bytes(iter.len())), to_integer(at(lane_head, adler_chunk_bytes(iter.len()))) - 4);
         rewrite(to_integer(((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len()))) + 4u64), to_integer((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len()))) + 4);
         rewrite(to_integer((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len()))), to_integer(bytes.len() - bytes.len() % 4u64) - to_integer(at(lane_head, adler_chunk_bytes(iter.len()))));
         close();
        }
        close();
       }
       have adler_chunk_bytes(iter.len()) % 4u64 == 0u64 by {
        apply(integer::uint64_remainder_to_integer(adler_chunk_bytes(iter.len()), 4u64));
        apply(adler_multiple_of_four(to_integer(iter.len())));
        have to_integer(adler_chunk_bytes(iter.len()) % 4u64) == 0 by {
         rewrite(to_integer(adler_chunk_bytes(iter.len()) % 4u64), truncating_remainder(to_integer(adler_chunk_bytes(iter.len())), 4));
         rewrite(to_integer(adler_chunk_bytes(iter.len())), to_integer(iter.len()) * 4);
         close();
        }
        close();
       }
       have adler_chunk_bytes(iter.len()) < at(lane_head, adler_chunk_bytes(iter.len())) by deduce(adler_chunk_bytes(iter.len()) == at(lane_head, adler_chunk_bytes(iter.len())) - 4u64, 4u64 <= at(lane_head, adler_chunk_bytes(iter.len())));
       have ((adler_chunk_bytes(iter.len()) as uint32) as int32) < at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) by deduce(((adler_chunk_bytes(iter.len()) as uint32) as int32) == at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4, 4 <= at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= 22204);
       have (((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) == (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) by deduce(((adler_chunk_bytes(iter.len()) as uint32) as int32) == at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4, 4 <= at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= 22204, (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) == old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)));
       have 0 <= (((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) by deduce((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) == (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), 4 <= at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= 22204, (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) == old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)));
       have (((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) <= 2147483643 by deduce((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) == (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), 4 <= at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= 22204, (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) == old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)));
       have to_integer(a) == at(lane_head, to_integer(a)) by close();
       have (((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) == prefix_model_count by close();
       have 0 <= prefix_model_count by close();
       have forall (k: int32) { 0 <= k and k < prefix_model_count implies bytes[k] == at(lane_head, bytes[k]) } by close();
       have to_integer(b) == at(lane_head, to_integer(b)) by close();
       apply(adler_spec_extensional(bytes.as_ptr(), at(lane_head, bytes.as_ptr()), prefix_model_count, at(lane_head, to_integer(a)), at(lane_head, to_integer(b))));
       have adler_spec_a(bytes.as_ptr(), (((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4), at(lane_head, to_integer(a))) == at(lane_head, adler_spec_a(bytes.as_ptr(), prefix_model_count, to_integer(a))) by {
        rewrite((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4), prefix_model_count);
        close();
       }
       have truncating_remainder(adler_lane_a(to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3]))), 65521) == adler_spec_a(bytes.as_ptr(), (((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4), to_integer(a)) by {  rewrite(at(vector_a, a_vec.0[0]), at(lane_head, a_vec.0[0])); rewrite(at(vector_a, a_vec.0[1]), at(lane_head, a_vec.0[1])); rewrite(at(vector_a, a_vec.0[2]), at(lane_head, a_vec.0[2])); rewrite(at(vector_a, a_vec.0[3]), at(lane_head, a_vec.0[3]));  rewrite(to_integer(a), at(lane_head, to_integer(a))); rewrite(adler_spec_a(bytes.as_ptr(), (((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4), at(lane_head, to_integer(a))), at(lane_head, adler_spec_a(bytes.as_ptr(), prefix_model_count, to_integer(a)))); close(); }
       have 0 <= to_integer(at(vector_a, a_vec.0[0])) by close();
       have 0 <= to_integer(at(vector_a, a_vec.0[1])) by close();
       have 0 <= to_integer(at(vector_a, a_vec.0[2])) by close();
       have 0 <= to_integer(at(vector_a, a_vec.0[3])) by close();
       have 0 <= adler_lane_a(to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3]))) by {
        reveal(adler_lane_a(to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3]))));
        rewrite(adler_lane_a(to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3]))), to_integer(a) + to_integer(at(vector_a, a_vec.0[0])) + to_integer(at(vector_a, a_vec.0[1])) + to_integer(at(vector_a, a_vec.0[2])) + to_integer(at(vector_a, a_vec.0[3])));
        deduce(0 <= to_integer(a), 0 <= to_integer(at(vector_a, a_vec.0[0])), 0 <= to_integer(at(vector_a, a_vec.0[1])), 0 <= to_integer(at(vector_a, a_vec.0[2])), 0 <= to_integer(at(vector_a, a_vec.0[3])));
       }
       have defined(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))) by {
        apply(integer::int32_sub_defined_of_nonneg_of_le((((bytes.len() - bytes.len() % 4u64) as uint32) as int32), ((adler_chunk_bytes(iter.len()) as uint32) as int32)));
        close();
       }
       have to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))) == to_integer((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) - to_integer(((adler_chunk_bytes(iter.len()) as uint32) as int32)) by close();
       have defined((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) by close();
       have 0 <= to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) by close();
       have to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) == to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))) - 4 by close();
       have to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) <= 2147483643 by deduce(to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) == to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))) - 4, to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))) == to_integer((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) - to_integer(((adler_chunk_bytes(iter.len()) as uint32) as int32)), (((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) <= 2147483643);
       apply(adler_prefix_a_step_four(bytes.as_ptr(), (((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4), to_integer(a), adler_lane_a(to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3])))));
       apply(integer::uint32_add_to_integer(at(vector_a, a_vec.0[0]), at(vector_a, val.0[0])));
       apply(integer::uint32_add_to_integer(at(vector_a, a_vec.0[1]), at(vector_a, val.0[1])));
       apply(integer::uint32_add_to_integer(at(vector_a, a_vec.0[2]), at(vector_a, val.0[2])));
       apply(integer::uint32_add_to_integer(at(vector_a, a_vec.0[3]), at(vector_a, val.0[3])));
       have defined((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 0) by close();
       have to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 0) == to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) by close();
       have to_integer(at(vector_a, val.0[0])) == to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)) by { rewrite(to_integer(at(vector_a, val.0[0])), to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 0] as int32))); close(); }
       have adler_lane_a(to_integer(a), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3])) == adler_lane_a(to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3]))) + (to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)) + to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 1] as int32)) + to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 2] as int32)) + to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 3] as int32))) by { reveal(adler_lane_a(to_integer(a), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]))); rewrite(adler_lane_a(to_integer(a), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3])), to_integer(a) + to_integer(a_vec.0[0]) + to_integer(a_vec.0[1]) + to_integer(a_vec.0[2]) + to_integer(a_vec.0[3])); reveal(adler_lane_a(to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3])))); rewrite(adler_lane_a(to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3]))), to_integer(a) + to_integer(at(vector_a, a_vec.0[0])) + to_integer(at(vector_a, a_vec.0[1])) + to_integer(at(vector_a, a_vec.0[2])) + to_integer(at(vector_a, a_vec.0[3]))); deduce(to_integer(a_vec.0[0]) == to_integer(at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0])), to_integer(at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0])) == to_integer(at(vector_a, a_vec.0[0])) + to_integer(at(vector_a, val.0[0])), to_integer(at(vector_a, val.0[0])) == to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)), to_integer(a_vec.0[1]) == to_integer(at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1])), to_integer(at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1])) == to_integer(at(vector_a, a_vec.0[1])) + to_integer(at(vector_a, val.0[1])), to_integer(at(vector_a, val.0[1])) == to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 1] as int32)), to_integer(a_vec.0[2]) == to_integer(at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2])), to_integer(at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2])) == to_integer(at(vector_a, a_vec.0[2])) + to_integer(at(vector_a, val.0[2])), to_integer(at(vector_a, val.0[2])) == to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 2] as int32)), to_integer(a_vec.0[3]) == to_integer(at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3])), to_integer(at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3])) == to_integer(at(vector_a, a_vec.0[3])) + to_integer(at(vector_a, val.0[3])), to_integer(at(vector_a, val.0[3])) == to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 3] as int32))); }
       have ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) == (((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 4 by deduce(((adler_chunk_bytes(iter.len()) as uint32) as int32) == at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4, 4 <= at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= 22204, (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) == old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)));
       have truncating_remainder(adler_lane_a(to_integer(a), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3])), 65521) == adler_spec_a(bytes.as_ptr(), ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)), to_integer(a)) by { rewrite(adler_lane_a(to_integer(a), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3])), adler_lane_a(to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3]))) + (to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)) + to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 1] as int32)) + to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 2] as int32)) + to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 3] as int32)))); rewrite(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)), (((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 4); close(); }
       have 0 <= to_integer(b);
       have to_integer(b) <= 4294967295;
       have to_integer(a) <= to_integer(65520u32);
       have to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) == to_integer((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32))) by {
        apply(adler_same_signed_index((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4), (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32))));
       }
       have 0 <= adler_lane_b(to_integer(b) + to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) * to_integer(a), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3])), to_integer(at(vector_a, b_vec.0[0])), to_integer(at(vector_a, b_vec.0[1])), to_integer(at(vector_a, b_vec.0[2])), to_integer(at(vector_a, b_vec.0[3]))) by { rewrite(to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)), to_integer((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)))); close(); }
       have adler_spec_b(bytes.as_ptr(), prefix_model_count, at(lane_head, to_integer(a)), at(lane_head, to_integer(b))) == at(lane_head, adler_spec_b(bytes.as_ptr(), prefix_model_count, to_integer(a), to_integer(b))) by close();
       have truncating_remainder(adler_lane_b(to_integer(b) + to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) * to_integer(a), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3])), to_integer(at(vector_a, b_vec.0[0])), to_integer(at(vector_a, b_vec.0[1])), to_integer(at(vector_a, b_vec.0[2])), to_integer(at(vector_a, b_vec.0[3]))), 65521) == adler_spec_b(bytes.as_ptr(), (((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4), to_integer(a), to_integer(b)) by {
        rewrite((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4), prefix_model_count);
        rewrite(to_integer(a), at(lane_head, to_integer(a)));
        rewrite(to_integer(b), at(lane_head, to_integer(b)));
        rewrite(at(vector_a, a_vec.0[1]), at(lane_head, a_vec.0[1]));
        rewrite(at(vector_a, a_vec.0[2]), at(lane_head, a_vec.0[2]));
        rewrite(at(vector_a, a_vec.0[3]), at(lane_head, a_vec.0[3]));
        rewrite(at(vector_a, b_vec.0[0]), at(lane_head, b_vec.0[0]));
        rewrite(at(vector_a, b_vec.0[1]), at(lane_head, b_vec.0[1]));
        rewrite(at(vector_a, b_vec.0[2]), at(lane_head, b_vec.0[2]));
        rewrite(at(vector_a, b_vec.0[3]), at(lane_head, b_vec.0[3]));
        rewrite(adler_spec_b(bytes.as_ptr(), prefix_model_count, at(lane_head, to_integer(a)), at(lane_head, to_integer(b))), at(lane_head, adler_spec_b(bytes.as_ptr(), prefix_model_count, to_integer(a), to_integer(b))));
        close();
       }
       apply(adler_prefix_b_step_four(bytes.as_ptr(), (((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4), to_integer(a), to_integer(b), adler_lane_a(to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3]))), adler_lane_b(to_integer(b) + to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) * to_integer(a), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3])), to_integer(at(vector_a, b_vec.0[0])), to_integer(at(vector_a, b_vec.0[1])), to_integer(at(vector_a, b_vec.0[2])), to_integer(at(vector_a, b_vec.0[3])))));
       have (((bytes.len() - bytes.len() % 4u64) as u32) as i32) <= 22204 by deduce((((bytes.len() - bytes.len() % 4u64) as u32) as i32) == old((((bytes.len() - bytes.len() % 4u64) as u32) as i32)), old((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) <= 22204);
       have 4 <= ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) by deduce(((adler_chunk_bytes(iter.len()) as uint32) as int32) == at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4, 4 <= at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)), at(lane_head, ((adler_chunk_bytes(iter.len()) as uint32) as int32)) <= old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= 22204, (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) == old((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)));
       have 4 <= to_integer((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) by deduce(to_integer((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) == to_integer((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) - to_integer(((adler_chunk_bytes(iter.len()) as uint32) as int32)), 4 <= ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)));
       apply(adler_small_prefix_integer_advance((((bytes.len() - bytes.len() % 4u64) as uint32) as int32), ((adler_chunk_bytes(iter.len()) as uint32) as int32)));
       have to_integer(b) + to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))) * to_integer(a) == (to_integer(b) + to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) * to_integer(a)) + 4 * to_integer(a) by { rewrite(to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))), to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) + 4); deduce(); }
       apply(integer::uint32_add_to_integer(at(vector_a, b_vec.0[0]), at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0])));
       apply(integer::uint32_add_to_integer(at(vector_a, b_vec.0[1]), at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1])));
       apply(integer::uint32_add_to_integer(at(vector_a, b_vec.0[2]), at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2])));
       apply(integer::uint32_add_to_integer(at(vector_a, b_vec.0[3]), at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3])));
       have to_integer(a_vec.0[0]) == to_integer(at(vector_a, a_vec.0[0])) + to_integer(at(vector_a, val.0[0])) by {
        rewrite(to_integer(a_vec.0[0]), to_integer(at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0])));
        close();
       }
       have to_integer(b_vec.0[0]) == to_integer(at(vector_a, b_vec.0[0])) + to_integer(at(vector_a, a_vec.0[0])) + to_integer(at(vector_a, val.0[0])) by {
        rewrite(to_integer(b_vec.0[0]), to_integer(at(vector_a, b_vec.0[0]) + (at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0]))));
        rewrite(to_integer(at(vector_a, b_vec.0[0]) + (at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0]))), to_integer(at(vector_a, b_vec.0[0])) + to_integer(at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0])));
        rewrite(to_integer(at(vector_a, a_vec.0[0]) + at(vector_a, val.0[0])), to_integer(at(vector_a, a_vec.0[0])) + to_integer(at(vector_a, val.0[0])));
        deduce();
       }
       have to_integer(a_vec.0[1]) == to_integer(at(vector_a, a_vec.0[1])) + to_integer(at(vector_a, val.0[1])) by {
        rewrite(to_integer(a_vec.0[1]), to_integer(at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1])));
        close();
       }
       have to_integer(b_vec.0[1]) == to_integer(at(vector_a, b_vec.0[1])) + to_integer(at(vector_a, a_vec.0[1])) + to_integer(at(vector_a, val.0[1])) by {
        rewrite(to_integer(b_vec.0[1]), to_integer(at(vector_a, b_vec.0[1]) + (at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1]))));
        rewrite(to_integer(at(vector_a, b_vec.0[1]) + (at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1]))), to_integer(at(vector_a, b_vec.0[1])) + to_integer(at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1])));
        rewrite(to_integer(at(vector_a, a_vec.0[1]) + at(vector_a, val.0[1])), to_integer(at(vector_a, a_vec.0[1])) + to_integer(at(vector_a, val.0[1])));
        deduce();
       }
       have to_integer(a_vec.0[2]) == to_integer(at(vector_a, a_vec.0[2])) + to_integer(at(vector_a, val.0[2])) by {
        rewrite(to_integer(a_vec.0[2]), to_integer(at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2])));
        close();
       }
       have to_integer(b_vec.0[2]) == to_integer(at(vector_a, b_vec.0[2])) + to_integer(at(vector_a, a_vec.0[2])) + to_integer(at(vector_a, val.0[2])) by {
        rewrite(to_integer(b_vec.0[2]), to_integer(at(vector_a, b_vec.0[2]) + (at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2]))));
        rewrite(to_integer(at(vector_a, b_vec.0[2]) + (at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2]))), to_integer(at(vector_a, b_vec.0[2])) + to_integer(at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2])));
        rewrite(to_integer(at(vector_a, a_vec.0[2]) + at(vector_a, val.0[2])), to_integer(at(vector_a, a_vec.0[2])) + to_integer(at(vector_a, val.0[2])));
        deduce();
       }
       have to_integer(a_vec.0[3]) == to_integer(at(vector_a, a_vec.0[3])) + to_integer(at(vector_a, val.0[3])) by {
        rewrite(to_integer(a_vec.0[3]), to_integer(at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3])));
        close();
       }
       have to_integer(b_vec.0[3]) == to_integer(at(vector_a, b_vec.0[3])) + to_integer(at(vector_a, a_vec.0[3])) + to_integer(at(vector_a, val.0[3])) by {
        rewrite(to_integer(b_vec.0[3]), to_integer(at(vector_a, b_vec.0[3]) + (at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3]))));
        rewrite(to_integer(at(vector_a, b_vec.0[3]) + (at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3]))), to_integer(at(vector_a, b_vec.0[3])) + to_integer(at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3])));
        rewrite(to_integer(at(vector_a, a_vec.0[3]) + at(vector_a, val.0[3])), to_integer(at(vector_a, a_vec.0[3])) + to_integer(at(vector_a, val.0[3])));
        deduce();
       }
       apply(adler_four_lane_state_step(to_integer(a), to_integer(b) + to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) * to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3])), to_integer(at(vector_a, b_vec.0[0])), to_integer(at(vector_a, b_vec.0[1])), to_integer(at(vector_a, b_vec.0[2])), to_integer(at(vector_a, b_vec.0[3])), to_integer(at(vector_a, val.0[0])), to_integer(at(vector_a, val.0[1])), to_integer(at(vector_a, val.0[2])), to_integer(at(vector_a, val.0[3]))));
       have adler_lane_b(to_integer(b) + to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])) == (adler_lane_b(to_integer(b) + to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) * to_integer(a), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3])), to_integer(at(vector_a, b_vec.0[0])), to_integer(at(vector_a, b_vec.0[1])), to_integer(at(vector_a, b_vec.0[2])), to_integer(at(vector_a, b_vec.0[3]))) + 4 * adler_lane_a(to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3]))) + (4 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)) + 3 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 1] as int32)) + 2 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 2] as int32)) + to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 3] as int32)))) by {
        rewrite(to_integer(b) + to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))) * to_integer(a), (to_integer(b) + to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) * to_integer(a)) + 4 * to_integer(a));
        rewrite(to_integer(a_vec.0[1]), to_integer(at(vector_a, a_vec.0[1])) + to_integer(at(vector_a, val.0[1])));
        rewrite(to_integer(a_vec.0[2]), to_integer(at(vector_a, a_vec.0[2])) + to_integer(at(vector_a, val.0[2])));
        rewrite(to_integer(a_vec.0[3]), to_integer(at(vector_a, a_vec.0[3])) + to_integer(at(vector_a, val.0[3])));
        rewrite(to_integer(b_vec.0[0]), to_integer(at(vector_a, b_vec.0[0])) + to_integer(at(vector_a, a_vec.0[0])) + to_integer(at(vector_a, val.0[0])));
        rewrite(to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)), to_integer(at(vector_a, val.0[0])));
        rewrite(to_integer(b_vec.0[1]), to_integer(at(vector_a, b_vec.0[1])) + to_integer(at(vector_a, a_vec.0[1])) + to_integer(at(vector_a, val.0[1])));
        rewrite(to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 1] as int32)), to_integer(at(vector_a, val.0[1])));
        rewrite(to_integer(b_vec.0[2]), to_integer(at(vector_a, b_vec.0[2])) + to_integer(at(vector_a, a_vec.0[2])) + to_integer(at(vector_a, val.0[2])));
        rewrite(to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 2] as int32)), to_integer(at(vector_a, val.0[2])));
        rewrite(to_integer(b_vec.0[3]), to_integer(at(vector_a, b_vec.0[3])) + to_integer(at(vector_a, a_vec.0[3])) + to_integer(at(vector_a, val.0[3])));
        rewrite(to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 3] as int32)), to_integer(at(vector_a, val.0[3])));
        deduce(adler_lane_b((to_integer(b) + to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) * to_integer(a)) + 4 * to_integer(a), to_integer(at(vector_a, a_vec.0[1])) + to_integer(at(vector_a, val.0[1])), to_integer(at(vector_a, a_vec.0[2])) + to_integer(at(vector_a, val.0[2])), to_integer(at(vector_a, a_vec.0[3])) + to_integer(at(vector_a, val.0[3])), to_integer(at(vector_a, b_vec.0[0])) + to_integer(at(vector_a, a_vec.0[0])) + to_integer(at(vector_a, val.0[0])), to_integer(at(vector_a, b_vec.0[1])) + to_integer(at(vector_a, a_vec.0[1])) + to_integer(at(vector_a, val.0[1])), to_integer(at(vector_a, b_vec.0[2])) + to_integer(at(vector_a, a_vec.0[2])) + to_integer(at(vector_a, val.0[2])), to_integer(at(vector_a, b_vec.0[3])) + to_integer(at(vector_a, a_vec.0[3])) + to_integer(at(vector_a, val.0[3]))) == adler_lane_b(to_integer(b) + to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) * to_integer(a), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3])), to_integer(at(vector_a, b_vec.0[0])), to_integer(at(vector_a, b_vec.0[1])), to_integer(at(vector_a, b_vec.0[2])), to_integer(at(vector_a, b_vec.0[3]))) + 4 * adler_lane_a(to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3]))) + 4 * to_integer(at(vector_a, val.0[0])) + 3 * to_integer(at(vector_a, val.0[1])) + 2 * to_integer(at(vector_a, val.0[2])) + to_integer(at(vector_a, val.0[3])));
       }
       have truncating_remainder(adler_lane_b(to_integer(b) + to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])), 65521) == adler_spec_b(bytes.as_ptr(), ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)), to_integer(a), to_integer(b)) by { rewrite(adler_lane_b(to_integer(b) + to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])), (adler_lane_b(to_integer(b) + to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) * to_integer(a), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3])), to_integer(at(vector_a, b_vec.0[0])), to_integer(at(vector_a, b_vec.0[1])), to_integer(at(vector_a, b_vec.0[2])), to_integer(at(vector_a, b_vec.0[3]))) + 4 * adler_lane_a(to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3]))) + (4 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)) + 3 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 1] as int32)) + 2 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 2] as int32)) + to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 3] as int32))))); rewrite(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)), (((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 4); close(); }
       apply(adler_byte_bounds(bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)]));
       apply(adler_byte_bounds(bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 1]));
       apply(adler_byte_bounds(bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 2]));
       apply(adler_byte_bounds(bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 3]));
       have 0 <= adler_lane_b(to_integer(b) + to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) * to_integer(a), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3])), to_integer(at(vector_a, b_vec.0[0])), to_integer(at(vector_a, b_vec.0[1])), to_integer(at(vector_a, b_vec.0[2])), to_integer(at(vector_a, b_vec.0[3]))) + 4 * adler_lane_a(to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3]))) by deduce(0 <= adler_lane_b(to_integer(b) + to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) * to_integer(a), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3])), to_integer(at(vector_a, b_vec.0[0])), to_integer(at(vector_a, b_vec.0[1])), to_integer(at(vector_a, b_vec.0[2])), to_integer(at(vector_a, b_vec.0[3]))), 0 <= adler_lane_a(to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3]))));
       have 0 <= (4 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32))) by {
        apply(integer::multiply_order_nonnegative(0, to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)), 4));
        apply(integer::multiply_commutative(to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)), 4));
        have 0 * 4 == 0 by close();
        apply(integer::le_substitute(0 * 4, to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)) * 4, 0, 4 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32))));
       }
       have 0 <= (4 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)) + 3 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 1] as int32))) by deduce(0 <= to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)), 0 <= to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 1] as int32)));
       have 0 <= (4 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)) + 3 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 1] as int32)) + 2 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 2] as int32))) by deduce(0 <= (4 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)) + 3 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 1] as int32))), 0 <= to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 2] as int32)));
       have 0 <= (4 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)) + 3 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 1] as int32)) + 2 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 2] as int32)) + to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 3] as int32))) by deduce(0 <= (4 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)) + 3 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 1] as int32)) + 2 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 2] as int32))), 0 <= to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 3] as int32)));
       have 0 <= adler_lane_b(to_integer(b) + to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])) by { rewrite(adler_lane_b(to_integer(b) + to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32))) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])), (adler_lane_b(to_integer(b) + to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) * to_integer(a), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3])), to_integer(at(vector_a, b_vec.0[0])), to_integer(at(vector_a, b_vec.0[1])), to_integer(at(vector_a, b_vec.0[2])), to_integer(at(vector_a, b_vec.0[3]))) + 4 * adler_lane_a(to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3]))) + (4 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)) + 3 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 1] as int32)) + 2 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 2] as int32)) + to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 3] as int32))))); deduce(0 <= adler_lane_b(to_integer(b) + to_integer((((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)) * to_integer(a), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3])), to_integer(at(vector_a, b_vec.0[0])), to_integer(at(vector_a, b_vec.0[1])), to_integer(at(vector_a, b_vec.0[2])), to_integer(at(vector_a, b_vec.0[3]))) + 4 * adler_lane_a(to_integer(a), to_integer(at(vector_a, a_vec.0[0])), to_integer(at(vector_a, a_vec.0[1])), to_integer(at(vector_a, a_vec.0[2])), to_integer(at(vector_a, a_vec.0[3]))), 0 <= (4 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4)] as int32)) + 3 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 1] as int32)) + 2 * to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 2] as int32)) + to_integer((bytes[(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(iter.len()) as uint32) as int32)) - 4) + 3] as int32)))); }
       have defined(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) - (((adler_chunk_bytes(iter.len()) as uint32) as int32)));
       have loop(2).iter.v.as_ptr() == byte_offset(at(lane_head, loop(2).iter.v.as_ptr()), 4) by close();
       have iter.len() == at(lane_head, iter.len()) - 1u64;
       have 0u64 < at(lane_head, iter.len());
       have iter.len() < at(lane_head, iter.len());
       have exists (offset: uint64) { offset == ((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len()))) } by { witness(((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len())))); close(); }
       let prior_offset = obtain(exists (offset: uint64) { offset == ((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len()))) });
       have at(lane_head, loop(2).iter.v.as_ptr()) == bytes.as_ptr() + prior_offset by {
        rewrite(prior_offset, ((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len()))));
        close();
       }
       have to_integer(prior_offset) <= 22207 by {
        rewrite(prior_offset, ((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len()))));
        close();
       }
       have to_integer(prior_offset) + 4 <= 18446744073709551615 by close();
       have (bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len()) == prior_offset + 4u64 by {
        rewrite(prior_offset, ((bytes.len() - bytes.len() % 4u64) - at(lane_head, adler_chunk_bytes(iter.len()))));
        close();
       }
       have byte_offset(bytes.as_ptr() + prior_offset, 4) == (bytes.as_ptr() + prior_offset) + 4u64 by deduce();
       apply(adler_uint64_pointer_association(bytes.as_ptr(), prior_offset, 4u64));
       have iter.v.as_ptr() == bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len())) by {
        rewrite(loop(2).iter.v.as_ptr(), byte_offset(at(lane_head, loop(2).iter.v.as_ptr()), 4));
        rewrite(at(lane_head, loop(2).iter.v.as_ptr()), bytes.as_ptr() + prior_offset);
        rewrite(byte_offset(bytes.as_ptr() + prior_offset, 4), (bytes.as_ptr() + prior_offset) + 4u64);
        rewrite((bytes.as_ptr() + prior_offset) + 4u64, bytes.as_ptr() + (prior_offset + 4u64));
        rewrite(((bytes.len() - bytes.len() % 4u64) - adler_chunk_bytes(iter.len())), prior_offset + 4u64);
        close();
       }
       have iter.chunk_size == 4u64 by close();
       apply(adler_multiple_of_4_step(at(lane_head, adler_chunk_bytes(iter.len()))));
       have adler_chunk_bytes(iter.len()) % 4u64 == 0u64 by {
        rewrite(adler_chunk_bytes(iter.len()), at(lane_head, adler_chunk_bytes(iter.len())) - 4u64);
        close();
       }
       have ((adler_chunk_bytes(iter.len()) as uint32) as int32) % 4 == 0 by {
        apply(integer::int32_remainder_to_integer(((adler_chunk_bytes(iter.len()) as uint32) as int32), 4));
        apply(integer::uint64_remainder_to_integer(adler_chunk_bytes(iter.len()), 4u64));
        have to_integer(((adler_chunk_bytes(iter.len()) as uint32) as int32) % 4) == 0 by {
         rewrite(to_integer(((adler_chunk_bytes(iter.len()) as uint32) as int32) % 4), truncating_remainder(to_integer(((adler_chunk_bytes(iter.len()) as uint32) as int32)), 4));
         rewrite(to_integer(((adler_chunk_bytes(iter.len()) as uint32) as int32)), to_integer(adler_chunk_bytes(iter.len())));
         rewrite(truncating_remainder(to_integer(adler_chunk_bytes(iter.len())), 4), to_integer(adler_chunk_bytes(iter.len()) % 4u64));
         close();
        }
        close();
       }
       have to_integer(iter.len()) + (iterations + 1) == to_integer((bytes.len() - bytes.len() % 4u64) / 4u64) by deduce(to_integer(iter.len()) == to_integer(at(lane_head, iter.len())) - 1, at(lane_head, to_integer(iter.len())) + iterations == to_integer((bytes.len() - bytes.len() % 4u64) / 4u64));
       have forall (k: int32) { 0 <= k and k < ((backing_length as u32) as i32) implies bytes[k] == old(bytes[k]) } by close();
       have adler_chunk_bytes(iter.len()) <= bytes.len() - bytes.len() % 4u64 by close();
       have 0u64 <= iter.len() by close();
       have at(lane_entry, iter.len()) == at(lane_head, iter.len()) by close();
       have iter.len() < at(lane_entry, iter.len()) by {
        rewrite(at(lane_entry, iter.len()), at(lane_head, iter.len()));
        close();
       }
      }
     }
     have loop(2).iter.len() == 0u64;
     have adler_chunk_bytes(loop(2).iter.len()) == 0u64 by { rewrite(loop(2).iter.len(), 0u64); apply(adler_chunk_bytes_zero()); close(); }
     have ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32) == 0 by { rewrite(adler_chunk_bytes(loop(2).iter.len()), 0u64); close(); }
     have truncating_remainder(adler_lane_a(to_integer(a), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3])), 65521) == adler_spec_a(bytes.as_ptr(), (((bytes.len() - bytes.len() % 4u64) as u32) as i32), to_integer(a)) by {
      have (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) == (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32) by { rewrite(((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32), 0); close(); }
      rewrite((((bytes.len() - bytes.len() % 4u64) as uint32) as int32), (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32));
      deduce(truncating_remainder(adler_lane_a(to_integer(a), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3])), 65521) == adler_spec_a(bytes.as_ptr(), ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)), to_integer(a)));
     }
     have truncating_remainder(adler_lane_b(to_integer(b) + to_integer((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])), 65521) == adler_spec_b(bytes.as_ptr(), (((bytes.len() - bytes.len() % 4u64) as u32) as i32), to_integer(a), to_integer(b)) by {
      have (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) == (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32) by { rewrite(((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32), 0); close(); }
      have to_integer((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) == to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) by deduce((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) == (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32));
      have adler_lane_b(to_integer(b) + to_integer((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])) == adler_lane_b(to_integer(b) + to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])) by { rewrite(to_integer((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)))); close(); }
      have adler_spec_b(bytes.as_ptr(), (((bytes.len() - bytes.len() % 4u64) as uint32) as int32), to_integer(a), to_integer(b)) == adler_spec_b(bytes.as_ptr(), ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)), to_integer(a), to_integer(b)) by deduce((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) == (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32));
      rewrite(adler_lane_b(to_integer(b) + to_integer((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])), adler_lane_b(to_integer(b) + to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])));
      rewrite(adler_spec_b(bytes.as_ptr(), (((bytes.len() - bytes.len() % 4u64) as uint32) as int32), to_integer(a), to_integer(b)), adler_spec_b(bytes.as_ptr(), ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)), to_integer(a), to_integer(b)));
      close();
     }
     have 0 <= adler_lane_b(to_integer(b) + to_integer((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) * to_integer(a), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])) by {
      have (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) == ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)) by { rewrite(((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32), 0); close(); }
      have to_integer((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) == to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32))) by deduce((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) == ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)));
      rewrite(to_integer((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)), to_integer(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - ((adler_chunk_bytes(loop(2).iter.len()) as uint32) as int32)))); close();
     }
     let vector_prefix = loop(2).exit;
     have forall (k: int32) { 0 <= k and k < ((backing_length as u32) as i32) implies bytes[k] == old(bytes[k]) } by close();
     have forall (k: int32) { 0 <= k and k < ((backing_length as u32) as i32) implies at(vector_prefix, bytes[k]) == old(bytes[k]) } by close();
     have truncating_remainder(adler_lane_b(to_integer(at(vector_prefix, b)) + to_integer((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) * to_integer(at(vector_prefix, a)), to_integer(at(vector_prefix, a_vec.0[1])), to_integer(at(vector_prefix, a_vec.0[2])), to_integer(at(vector_prefix, a_vec.0[3])), to_integer(at(vector_prefix, b_vec.0[0])), to_integer(at(vector_prefix, b_vec.0[1])), to_integer(at(vector_prefix, b_vec.0[2])), to_integer(at(vector_prefix, b_vec.0[3]))), 65521) == at(vector_prefix, adler_spec_b(bytes.as_ptr(), (((bytes.len() - bytes.len() % 4u64) as u32) as i32), to_integer(at(vector_prefix, a)), to_integer(at(vector_prefix, b))));
     have 0 <= adler_lane_b(to_integer(at(vector_prefix, b)) + to_integer((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) * to_integer(at(vector_prefix, a)), to_integer(at(vector_prefix, a_vec.0[1])), to_integer(at(vector_prefix, a_vec.0[2])), to_integer(at(vector_prefix, a_vec.0[3])), to_integer(at(vector_prefix, b_vec.0[0])), to_integer(at(vector_prefix, b_vec.0[1])), to_integer(at(vector_prefix, b_vec.0[2])), to_integer(at(vector_prefix, b_vec.0[3])));
     have truncating_remainder(adler_lane_a(to_integer(at(vector_prefix, a)), to_integer(at(vector_prefix, a_vec.0[0])), to_integer(at(vector_prefix, a_vec.0[1])), to_integer(at(vector_prefix, a_vec.0[2])), to_integer(at(vector_prefix, a_vec.0[3]))), 65521) == at(vector_prefix, adler_spec_a(bytes.as_ptr(), (((bytes.len() - bytes.len() % 4u64) as u32) as i32), to_integer(at(vector_prefix, a))));
     have 0 <= to_integer((at(vector_prefix, a)));
     have to_integer((at(vector_prefix, a))) <= 4294967295;
     have 0 <= to_integer((at(vector_prefix, a_vec.0[0])));
     have to_integer((at(vector_prefix, a_vec.0[0]))) <= 4294967295;
     have 0 <= to_integer((at(vector_prefix, a_vec.0[1])));
     have to_integer((at(vector_prefix, a_vec.0[1]))) <= 4294967295;
     have 0 <= to_integer((at(vector_prefix, a_vec.0[2])));
     have to_integer((at(vector_prefix, a_vec.0[2]))) <= 4294967295;
     have 0 <= to_integer((at(vector_prefix, a_vec.0[3])));
     have to_integer((at(vector_prefix, a_vec.0[3]))) <= 4294967295;
     apply(adler_lane_a_reduction(to_integer(at(vector_prefix, a)), to_integer(at(vector_prefix, a_vec.0[0])), to_integer(at(vector_prefix, a_vec.0[1])), to_integer(at(vector_prefix, a_vec.0[2])), to_integer(at(vector_prefix, a_vec.0[3]))));
     have remainder.len() == old(bytes.len()) % 4u64 by close();
     step_until(statement(11).entry);
     have remainder_chunk.len() == bytes.len() - bytes.len() % 4u64 by close();
     apply(adler_small_length_cast(bytes.len() - bytes.len() % 4u64));
     have (remainder_chunk.len() as u32) <= 22204u32 by {
      rewrite(remainder_chunk.len(), bytes.len() - bytes.len() % 4u64);
      close();
     }
     have a <= 65520u32 by close();
     apply(adler_scalar_batch_product_bound((remainder_chunk.len() as u32), a));
     have to_integer((remainder_chunk.len() as u32)) * to_integer(a) <= 4294967295 by close();
     apply(integer::uint32_mul_guard_of_integer_bound((remainder_chunk.len() as u32), a));
     apply(integer::uint32_multiply_to_integer((remainder_chunk.len() as u32), a));
     apply(adler_count_observation(bytes.len() - bytes.len() % 4u64));
     have to_integer((remainder_chunk.len() as u32)) == to_integer(((bytes.len() - bytes.len() % 4u64) as u32 as i32)) by {
      rewrite(remainder_chunk.len(), bytes.len() - bytes.len() % 4u64);
      close();
     }
     have to_integer(((remainder_chunk.len() as u32) * a)) <= 1454806080 by close();
     have b <= 65520u32 by close();
     have to_integer(b) + to_integer(((remainder_chunk.len() as u32) * a)) <= 4294967295 by deduce(
      to_integer(b) <= 65520,
      to_integer(((remainder_chunk.len() as u32) * a)) <= 1454806080
     );
     apply(integer::uint32_add_to_integer(b, ((remainder_chunk.len() as u32) * a)));
     let deferred_b = statement(11).entry;
     have to_integer(at(deferred_b, b)) == to_integer(at(vector_prefix, b)) by close();
     have to_integer(at(deferred_b, ((remainder_chunk.len() as u32) * a))) == to_integer(((bytes.len() - bytes.len() % 4u64) as u32 as i32)) * to_integer(at(vector_prefix, a)) by close();
     if a == 0u32 {
      step_until(statement(12).entry);
     } else {
      step_until(statement(12).entry);
     }
     let reduction_a = statement(12).entry;
     have to_integer(at(reduction_a, a_vec.0[0])) == to_integer(at(vector_prefix, a_vec.0[0]));
     have to_integer(at(reduction_a, a_vec.0[1])) == to_integer(at(vector_prefix, a_vec.0[1]));
     have to_integer(at(reduction_a, a_vec.0[2])) == to_integer(at(vector_prefix, a_vec.0[2]));
     have to_integer(at(reduction_a, a_vec.0[3])) == to_integer(at(vector_prefix, a_vec.0[3]));
     step_until(statement(13).entry);
     let reduction_b = statement(13).entry;
     have to_integer(at(reduction_b, b_vec.0[0])) == to_integer(at(vector_prefix, b_vec.0[0]));
     have to_integer(at(reduction_b, b_vec.0[1])) == to_integer(at(vector_prefix, b_vec.0[1]));
     have to_integer(at(reduction_b, b_vec.0[2])) == to_integer(at(vector_prefix, b_vec.0[2]));
     have to_integer(at(reduction_b, b_vec.0[3])) == to_integer(at(vector_prefix, b_vec.0[3]));
     step_until(statement(14).entry);
     let before_scalar_mod = statement(14).entry;
     have at(before_scalar_mod, b) == at(deferred_b, b) + at(deferred_b, ((remainder_chunk.len() as u32) * a));
     have to_integer(at(before_scalar_mod, b)) == to_integer(at(deferred_b, b) + at(deferred_b, ((remainder_chunk.len() as u32) * a))) by deduce(at(before_scalar_mod, b) == at(deferred_b, b) + at(deferred_b, ((remainder_chunk.len() as u32) * a)));
     have to_integer(at(before_scalar_mod, b)) == to_integer(at(vector_prefix, b)) + to_integer((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) * to_integer(at(vector_prefix, a)) by {
      rewrite(to_integer(at(before_scalar_mod, b)), to_integer(at(deferred_b, b) + at(deferred_b, ((remainder_chunk.len() as u32) * a))));
      rewrite(to_integer(at(deferred_b, b) + at(deferred_b, ((remainder_chunk.len() as u32) * a))), to_integer(at(deferred_b, b)) + to_integer(at(deferred_b, ((remainder_chunk.len() as u32) * a))));
      apply(integer::equal_add(to_integer(at(deferred_b, b)), to_integer(at(vector_prefix, b)), to_integer(at(deferred_b, ((remainder_chunk.len() as u32) * a))), to_integer((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) * to_integer(at(vector_prefix, a))));
     }

     have 0 <= to_integer(at(before_scalar_mod, b));
     have to_integer(at(before_scalar_mod, b)) <= 4294967295;
     have 0 <= to_integer(at(vector_prefix, b)) + to_integer((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) * to_integer(at(vector_prefix, a)) by deduce(0 <= to_integer(at(before_scalar_mod, b)), to_integer(at(before_scalar_mod, b)) == to_integer(at(vector_prefix, b)) + to_integer((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) * to_integer(at(vector_prefix, a)));
     have 0 <= to_integer((at(vector_prefix, b_vec.0[0])));
     have to_integer((at(vector_prefix, b_vec.0[0]))) <= 4294967295;
     have 0 <= to_integer((at(vector_prefix, b_vec.0[1])));
     have to_integer((at(vector_prefix, b_vec.0[1]))) <= 4294967295;
     have 0 <= to_integer((at(vector_prefix, b_vec.0[2])));
     have to_integer((at(vector_prefix, b_vec.0[2]))) <= 4294967295;
     have 0 <= to_integer((at(vector_prefix, b_vec.0[3])));
     have to_integer((at(vector_prefix, b_vec.0[3]))) <= 4294967295;
     apply(adler_lane_b_reduction(to_integer(at(vector_prefix, b)) + to_integer((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) * to_integer(at(vector_prefix, a)), to_integer(at(vector_prefix, a_vec.0[1])), to_integer(at(vector_prefix, a_vec.0[2])), to_integer(at(vector_prefix, a_vec.0[3])), to_integer(at(vector_prefix, b_vec.0[0])), to_integer(at(vector_prefix, b_vec.0[1])), to_integer(at(vector_prefix, b_vec.0[2])), to_integer(at(vector_prefix, b_vec.0[3]))));
     have statement(13).call(0).result == 65521u32;
     have 65521u32 == statement(13).call(0).result by deduce(statement(13).call(0).result == 65521u32);
     have b_vec.0[0] < statement(13).call(0).result;
     have b_vec.0[0] < 65521u32 by { rewrite(65521u32, statement(13).call(0).result); close(); }
     have b_vec.0[0] <= 4294967295u32 / 4u32 by {
      have to_integer(b_vec.0[0]) <= to_integer(65521u32);
      have to_integer(65521u32) <= to_integer(4294967295u32 / 4u32) by close();
      apply(integer::le_trans(to_integer(b_vec.0[0]), to_integer(65521u32), to_integer(4294967295u32 / 4u32)));
      apply(integer::uint32_le_of_to_integer_le(b_vec.0[0], 4294967295u32 / 4u32));
     }
     have b_vec.0[1] < statement(13).call(0).result;
     have b_vec.0[1] < 65521u32 by { rewrite(65521u32, statement(13).call(0).result); close(); }
     have b_vec.0[1] <= 4294967295u32 / 4u32 by {
      have to_integer(b_vec.0[1]) <= to_integer(65521u32);
      have to_integer(65521u32) <= to_integer(4294967295u32 / 4u32) by close();
      apply(integer::le_trans(to_integer(b_vec.0[1]), to_integer(65521u32), to_integer(4294967295u32 / 4u32)));
      apply(integer::uint32_le_of_to_integer_le(b_vec.0[1], 4294967295u32 / 4u32));
     }
     have b_vec.0[2] < statement(13).call(0).result;
     have b_vec.0[2] < 65521u32 by { rewrite(65521u32, statement(13).call(0).result); close(); }
     have b_vec.0[2] <= 4294967295u32 / 4u32 by {
      have to_integer(b_vec.0[2]) <= to_integer(65521u32);
      have to_integer(65521u32) <= to_integer(4294967295u32 / 4u32) by close();
      apply(integer::le_trans(to_integer(b_vec.0[2]), to_integer(65521u32), to_integer(4294967295u32 / 4u32)));
      apply(integer::uint32_le_of_to_integer_le(b_vec.0[2], 4294967295u32 / 4u32));
     }
     have b_vec.0[3] < statement(13).call(0).result;
     have b_vec.0[3] < 65521u32 by { rewrite(65521u32, statement(13).call(0).result); close(); }
     have b_vec.0[3] <= 4294967295u32 / 4u32 by {
      have to_integer(b_vec.0[3]) <= to_integer(65521u32);
      have to_integer(65521u32) <= to_integer(4294967295u32 / 4u32) by close();
      apply(integer::le_trans(to_integer(b_vec.0[3]), to_integer(65521u32), to_integer(4294967295u32 / 4u32)));
      apply(integer::uint32_le_of_to_integer_le(b_vec.0[3], 4294967295u32 / 4u32));
     }
     have to_integer((b_vec.0[0])) < to_integer(65521u32);
     have to_integer(b_vec.0[0]) <= 65520 by deduce(to_integer(b_vec.0[0]) < 65521);
     have to_integer((b_vec.0[1])) < to_integer(65521u32);
     have to_integer(b_vec.0[1]) <= 65520 by deduce(to_integer(b_vec.0[1]) < 65521);
     have to_integer((b_vec.0[2])) < to_integer(65521u32);
     have to_integer(b_vec.0[2]) <= 65520 by deduce(to_integer(b_vec.0[2]) < 65521);
     have to_integer((b_vec.0[3])) < to_integer(65521u32);
     have to_integer(b_vec.0[3]) <= 65520 by deduce(to_integer(b_vec.0[3]) < 65521);
     have to_integer(a) == to_integer(at(vector_prefix, a));
     have statement(12).call(0).result == 65521u32;
     have a_vec.0[0] == at(reduction_a, a_vec.0[0]) % statement(12).call(0).result;
     have a_vec.0[0] == at(reduction_a, a_vec.0[0]) % 65521u32 by { rewrite(a_vec.0[0], at(reduction_a, a_vec.0[0]) % statement(12).call(0).result); deduce(statement(12).call(0).result == 65521u32); }
     have to_integer((at(reduction_a, a_vec.0[0])) % 65521u32) == truncating_remainder(to_integer((at(reduction_a, a_vec.0[0]))), to_integer(65521u32)) by { apply(integer::uint32_remainder_to_integer((at(reduction_a, a_vec.0[0])), 65521u32)); }
     have to_integer(a_vec.0[0]) == to_integer(at(reduction_a, a_vec.0[0]) % 65521u32) by deduce(a_vec.0[0] == at(reduction_a, a_vec.0[0]) % 65521u32);
     have truncating_remainder(to_integer(at(reduction_a, a_vec.0[0])), 65521) == truncating_remainder(to_integer(at(vector_prefix, a_vec.0[0])), 65521) by { rewrite(to_integer(at(reduction_a, a_vec.0[0])), to_integer(at(vector_prefix, a_vec.0[0]))); close(); }
     have to_integer(a_vec.0[0]) == truncating_remainder(to_integer(at(vector_prefix, a_vec.0[0])), 65521) by deduce(to_integer(a_vec.0[0]) == to_integer(at(reduction_a, a_vec.0[0]) % 65521u32), to_integer(at(reduction_a, a_vec.0[0]) % 65521u32) == truncating_remainder(to_integer(at(reduction_a, a_vec.0[0])), to_integer(65521u32)), truncating_remainder(to_integer(at(reduction_a, a_vec.0[0])), 65521) == truncating_remainder(to_integer(at(vector_prefix, a_vec.0[0])), 65521));
     have a_vec.0[1] == at(reduction_a, a_vec.0[1]) % statement(12).call(0).result;
     have a_vec.0[1] == at(reduction_a, a_vec.0[1]) % 65521u32 by { rewrite(a_vec.0[1], at(reduction_a, a_vec.0[1]) % statement(12).call(0).result); deduce(statement(12).call(0).result == 65521u32); }
     have to_integer((at(reduction_a, a_vec.0[1])) % 65521u32) == truncating_remainder(to_integer((at(reduction_a, a_vec.0[1]))), to_integer(65521u32)) by { apply(integer::uint32_remainder_to_integer((at(reduction_a, a_vec.0[1])), 65521u32)); }
     have to_integer(a_vec.0[1]) == to_integer(at(reduction_a, a_vec.0[1]) % 65521u32) by deduce(a_vec.0[1] == at(reduction_a, a_vec.0[1]) % 65521u32);
     have truncating_remainder(to_integer(at(reduction_a, a_vec.0[1])), 65521) == truncating_remainder(to_integer(at(vector_prefix, a_vec.0[1])), 65521) by { rewrite(to_integer(at(reduction_a, a_vec.0[1])), to_integer(at(vector_prefix, a_vec.0[1]))); close(); }
     have to_integer(a_vec.0[1]) == truncating_remainder(to_integer(at(vector_prefix, a_vec.0[1])), 65521) by deduce(to_integer(a_vec.0[1]) == to_integer(at(reduction_a, a_vec.0[1]) % 65521u32), to_integer(at(reduction_a, a_vec.0[1]) % 65521u32) == truncating_remainder(to_integer(at(reduction_a, a_vec.0[1])), to_integer(65521u32)), truncating_remainder(to_integer(at(reduction_a, a_vec.0[1])), 65521) == truncating_remainder(to_integer(at(vector_prefix, a_vec.0[1])), 65521));
     have a_vec.0[2] == at(reduction_a, a_vec.0[2]) % statement(12).call(0).result;
     have a_vec.0[2] == at(reduction_a, a_vec.0[2]) % 65521u32 by { rewrite(a_vec.0[2], at(reduction_a, a_vec.0[2]) % statement(12).call(0).result); deduce(statement(12).call(0).result == 65521u32); }
     have to_integer((at(reduction_a, a_vec.0[2])) % 65521u32) == truncating_remainder(to_integer((at(reduction_a, a_vec.0[2]))), to_integer(65521u32)) by { apply(integer::uint32_remainder_to_integer((at(reduction_a, a_vec.0[2])), 65521u32)); }
     have to_integer(a_vec.0[2]) == to_integer(at(reduction_a, a_vec.0[2]) % 65521u32) by deduce(a_vec.0[2] == at(reduction_a, a_vec.0[2]) % 65521u32);
     have truncating_remainder(to_integer(at(reduction_a, a_vec.0[2])), 65521) == truncating_remainder(to_integer(at(vector_prefix, a_vec.0[2])), 65521) by { rewrite(to_integer(at(reduction_a, a_vec.0[2])), to_integer(at(vector_prefix, a_vec.0[2]))); close(); }
     have to_integer(a_vec.0[2]) == truncating_remainder(to_integer(at(vector_prefix, a_vec.0[2])), 65521) by deduce(to_integer(a_vec.0[2]) == to_integer(at(reduction_a, a_vec.0[2]) % 65521u32), to_integer(at(reduction_a, a_vec.0[2]) % 65521u32) == truncating_remainder(to_integer(at(reduction_a, a_vec.0[2])), to_integer(65521u32)), truncating_remainder(to_integer(at(reduction_a, a_vec.0[2])), 65521) == truncating_remainder(to_integer(at(vector_prefix, a_vec.0[2])), 65521));
     have a_vec.0[3] == at(reduction_a, a_vec.0[3]) % statement(12).call(0).result;
     have a_vec.0[3] == at(reduction_a, a_vec.0[3]) % 65521u32 by { rewrite(a_vec.0[3], at(reduction_a, a_vec.0[3]) % statement(12).call(0).result); deduce(statement(12).call(0).result == 65521u32); }
     have to_integer((at(reduction_a, a_vec.0[3])) % 65521u32) == truncating_remainder(to_integer((at(reduction_a, a_vec.0[3]))), to_integer(65521u32)) by { apply(integer::uint32_remainder_to_integer((at(reduction_a, a_vec.0[3])), 65521u32)); }
     have to_integer(a_vec.0[3]) == to_integer(at(reduction_a, a_vec.0[3]) % 65521u32) by deduce(a_vec.0[3] == at(reduction_a, a_vec.0[3]) % 65521u32);
     have truncating_remainder(to_integer(at(reduction_a, a_vec.0[3])), 65521) == truncating_remainder(to_integer(at(vector_prefix, a_vec.0[3])), 65521) by { rewrite(to_integer(at(reduction_a, a_vec.0[3])), to_integer(at(vector_prefix, a_vec.0[3]))); close(); }
     have to_integer(a_vec.0[3]) == truncating_remainder(to_integer(at(vector_prefix, a_vec.0[3])), 65521) by deduce(to_integer(a_vec.0[3]) == to_integer(at(reduction_a, a_vec.0[3]) % 65521u32), to_integer(at(reduction_a, a_vec.0[3]) % 65521u32) == truncating_remainder(to_integer(at(reduction_a, a_vec.0[3])), to_integer(65521u32)), truncating_remainder(to_integer(at(reduction_a, a_vec.0[3])), 65521) == truncating_remainder(to_integer(at(vector_prefix, a_vec.0[3])), 65521));
     have truncating_remainder(adler_lane_a(to_integer(a), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3])), 65521) == at(vector_prefix, adler_spec_a(bytes.as_ptr(), (((bytes.len() - bytes.len() % 4u64) as u32) as i32), to_integer(at(vector_prefix, a)))) by { rewrite(to_integer(a), to_integer(at(vector_prefix, a))); rewrite(to_integer(a_vec.0[0]), truncating_remainder(to_integer(at(vector_prefix, a_vec.0[0])), 65521)); rewrite(to_integer(a_vec.0[1]), truncating_remainder(to_integer(at(vector_prefix, a_vec.0[1])), 65521)); rewrite(to_integer(a_vec.0[2]), truncating_remainder(to_integer(at(vector_prefix, a_vec.0[2])), 65521)); rewrite(to_integer(a_vec.0[3]), truncating_remainder(to_integer(at(vector_prefix, a_vec.0[3])), 65521)); apply(integer::equal_substitute(truncating_remainder(adler_lane_a(to_integer(at(vector_prefix, a)), to_integer(at(vector_prefix, a_vec.0[0])), to_integer(at(vector_prefix, a_vec.0[1])), to_integer(at(vector_prefix, a_vec.0[2])), to_integer(at(vector_prefix, a_vec.0[3]))), 65521), truncating_remainder(adler_lane_a(to_integer(at(vector_prefix, a)), to_integer(at(vector_prefix, a_vec.0[0])), to_integer(at(vector_prefix, a_vec.0[1])), to_integer(at(vector_prefix, a_vec.0[2])), to_integer(at(vector_prefix, a_vec.0[3]))), 65521), truncating_remainder(adler_lane_a(to_integer(at(vector_prefix, a)), truncating_remainder(to_integer(at(vector_prefix, a_vec.0[0])), 65521), truncating_remainder(to_integer(at(vector_prefix, a_vec.0[1])), 65521), truncating_remainder(to_integer(at(vector_prefix, a_vec.0[2])), 65521), truncating_remainder(to_integer(at(vector_prefix, a_vec.0[3])), 65521)), 65521), at(vector_prefix, adler_spec_a(bytes.as_ptr(), (((bytes.len() - bytes.len() % 4u64) as u32) as i32), to_integer(at(vector_prefix, a)))))); }
     have b_vec.0[0] == at(reduction_b, b_vec.0[0]) % statement(13).call(0).result;
     have b_vec.0[0] == at(reduction_b, b_vec.0[0]) % 65521u32 by { rewrite(b_vec.0[0], at(reduction_b, b_vec.0[0]) % statement(13).call(0).result); deduce(statement(13).call(0).result == 65521u32); }
     have to_integer((at(reduction_b, b_vec.0[0])) % 65521u32) == truncating_remainder(to_integer((at(reduction_b, b_vec.0[0]))), to_integer(65521u32)) by { apply(integer::uint32_remainder_to_integer((at(reduction_b, b_vec.0[0])), 65521u32)); }
     have to_integer(b_vec.0[0]) == to_integer(at(reduction_b, b_vec.0[0]) % 65521u32) by deduce(b_vec.0[0] == at(reduction_b, b_vec.0[0]) % 65521u32);
     have truncating_remainder(to_integer(at(reduction_b, b_vec.0[0])), 65521) == truncating_remainder(to_integer(at(vector_prefix, b_vec.0[0])), 65521) by { rewrite(to_integer(at(reduction_b, b_vec.0[0])), to_integer(at(vector_prefix, b_vec.0[0]))); close(); }
     have to_integer(b_vec.0[0]) == truncating_remainder(to_integer(at(vector_prefix, b_vec.0[0])), 65521) by deduce(to_integer(b_vec.0[0]) == to_integer(at(reduction_b, b_vec.0[0]) % 65521u32), to_integer(at(reduction_b, b_vec.0[0]) % 65521u32) == truncating_remainder(to_integer(at(reduction_b, b_vec.0[0])), to_integer(65521u32)), truncating_remainder(to_integer(at(reduction_b, b_vec.0[0])), 65521) == truncating_remainder(to_integer(at(vector_prefix, b_vec.0[0])), 65521));
     have b_vec.0[1] == at(reduction_b, b_vec.0[1]) % statement(13).call(0).result;
     have b_vec.0[1] == at(reduction_b, b_vec.0[1]) % 65521u32 by { rewrite(b_vec.0[1], at(reduction_b, b_vec.0[1]) % statement(13).call(0).result); deduce(statement(13).call(0).result == 65521u32); }
     have to_integer((at(reduction_b, b_vec.0[1])) % 65521u32) == truncating_remainder(to_integer((at(reduction_b, b_vec.0[1]))), to_integer(65521u32)) by { apply(integer::uint32_remainder_to_integer((at(reduction_b, b_vec.0[1])), 65521u32)); }
     have to_integer(b_vec.0[1]) == to_integer(at(reduction_b, b_vec.0[1]) % 65521u32) by deduce(b_vec.0[1] == at(reduction_b, b_vec.0[1]) % 65521u32);
     have truncating_remainder(to_integer(at(reduction_b, b_vec.0[1])), 65521) == truncating_remainder(to_integer(at(vector_prefix, b_vec.0[1])), 65521) by { rewrite(to_integer(at(reduction_b, b_vec.0[1])), to_integer(at(vector_prefix, b_vec.0[1]))); close(); }
     have to_integer(b_vec.0[1]) == truncating_remainder(to_integer(at(vector_prefix, b_vec.0[1])), 65521) by deduce(to_integer(b_vec.0[1]) == to_integer(at(reduction_b, b_vec.0[1]) % 65521u32), to_integer(at(reduction_b, b_vec.0[1]) % 65521u32) == truncating_remainder(to_integer(at(reduction_b, b_vec.0[1])), to_integer(65521u32)), truncating_remainder(to_integer(at(reduction_b, b_vec.0[1])), 65521) == truncating_remainder(to_integer(at(vector_prefix, b_vec.0[1])), 65521));
     have b_vec.0[2] == at(reduction_b, b_vec.0[2]) % statement(13).call(0).result;
     have b_vec.0[2] == at(reduction_b, b_vec.0[2]) % 65521u32 by { rewrite(b_vec.0[2], at(reduction_b, b_vec.0[2]) % statement(13).call(0).result); deduce(statement(13).call(0).result == 65521u32); }
     have to_integer((at(reduction_b, b_vec.0[2])) % 65521u32) == truncating_remainder(to_integer((at(reduction_b, b_vec.0[2]))), to_integer(65521u32)) by { apply(integer::uint32_remainder_to_integer((at(reduction_b, b_vec.0[2])), 65521u32)); }
     have to_integer(b_vec.0[2]) == to_integer(at(reduction_b, b_vec.0[2]) % 65521u32) by deduce(b_vec.0[2] == at(reduction_b, b_vec.0[2]) % 65521u32);
     have truncating_remainder(to_integer(at(reduction_b, b_vec.0[2])), 65521) == truncating_remainder(to_integer(at(vector_prefix, b_vec.0[2])), 65521) by { rewrite(to_integer(at(reduction_b, b_vec.0[2])), to_integer(at(vector_prefix, b_vec.0[2]))); close(); }
     have to_integer(b_vec.0[2]) == truncating_remainder(to_integer(at(vector_prefix, b_vec.0[2])), 65521) by deduce(to_integer(b_vec.0[2]) == to_integer(at(reduction_b, b_vec.0[2]) % 65521u32), to_integer(at(reduction_b, b_vec.0[2]) % 65521u32) == truncating_remainder(to_integer(at(reduction_b, b_vec.0[2])), to_integer(65521u32)), truncating_remainder(to_integer(at(reduction_b, b_vec.0[2])), 65521) == truncating_remainder(to_integer(at(vector_prefix, b_vec.0[2])), 65521));
     have b_vec.0[3] == at(reduction_b, b_vec.0[3]) % statement(13).call(0).result;
     have b_vec.0[3] == at(reduction_b, b_vec.0[3]) % 65521u32 by { rewrite(b_vec.0[3], at(reduction_b, b_vec.0[3]) % statement(13).call(0).result); deduce(statement(13).call(0).result == 65521u32); }
     have to_integer((at(reduction_b, b_vec.0[3])) % 65521u32) == truncating_remainder(to_integer((at(reduction_b, b_vec.0[3]))), to_integer(65521u32)) by { apply(integer::uint32_remainder_to_integer((at(reduction_b, b_vec.0[3])), 65521u32)); }
     have to_integer(b_vec.0[3]) == to_integer(at(reduction_b, b_vec.0[3]) % 65521u32) by deduce(b_vec.0[3] == at(reduction_b, b_vec.0[3]) % 65521u32);
     have truncating_remainder(to_integer(at(reduction_b, b_vec.0[3])), 65521) == truncating_remainder(to_integer(at(vector_prefix, b_vec.0[3])), 65521) by { rewrite(to_integer(at(reduction_b, b_vec.0[3])), to_integer(at(vector_prefix, b_vec.0[3]))); close(); }
     have to_integer(b_vec.0[3]) == truncating_remainder(to_integer(at(vector_prefix, b_vec.0[3])), 65521) by deduce(to_integer(b_vec.0[3]) == to_integer(at(reduction_b, b_vec.0[3]) % 65521u32), to_integer(at(reduction_b, b_vec.0[3]) % 65521u32) == truncating_remainder(to_integer(at(reduction_b, b_vec.0[3])), to_integer(65521u32)), truncating_remainder(to_integer(at(reduction_b, b_vec.0[3])), 65521) == truncating_remainder(to_integer(at(vector_prefix, b_vec.0[3])), 65521));
     step_until(statement(15).entry);
     have statement(14).call(0).result == 65521u32;
     have b == at(before_scalar_mod, b) % statement(14).call(0).result;
     have b == at(before_scalar_mod, b) % 65521u32 by { rewrite(b, at(before_scalar_mod, b) % statement(14).call(0).result); deduce(statement(14).call(0).result == 65521u32); }
     have to_integer(at(before_scalar_mod, b) % 65521u32) == truncating_remainder(to_integer(at(before_scalar_mod, b)), to_integer(65521u32)) by { apply(integer::uint32_remainder_to_integer(at(before_scalar_mod, b), 65521u32)); }
     have to_integer(b) == to_integer(at(before_scalar_mod, b) % 65521u32) by deduce(b == at(before_scalar_mod, b) % 65521u32);
     have truncating_remainder(to_integer(at(before_scalar_mod, b)), 65521) == truncating_remainder(to_integer(at(vector_prefix, b)) + to_integer((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) * to_integer(at(vector_prefix, a)), 65521) by { rewrite(to_integer(at(before_scalar_mod, b)), to_integer(at(vector_prefix, b)) + to_integer((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) * to_integer(at(vector_prefix, a))); close(); }
     have to_integer(b) == truncating_remainder(to_integer(at(vector_prefix, b)) + to_integer((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) * to_integer(at(vector_prefix, a)), 65521) by {
      rewrite(to_integer(b), to_integer(at(before_scalar_mod, b) % 65521u32));
      rewrite(to_integer(at(before_scalar_mod, b) % 65521u32), truncating_remainder(to_integer(at(before_scalar_mod, b)), to_integer(65521u32)));
      deduce(truncating_remainder(to_integer(at(before_scalar_mod, b)), 65521) == truncating_remainder(to_integer(at(vector_prefix, b)) + to_integer((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) * to_integer(at(vector_prefix, a)), 65521));
     }
     have truncating_remainder(adler_lane_b(to_integer(b), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]), to_integer(b_vec.0[0]), to_integer(b_vec.0[1]), to_integer(b_vec.0[2]), to_integer(b_vec.0[3])), 65521) == at(vector_prefix, adler_spec_b(bytes.as_ptr(), (((bytes.len() - bytes.len() % 4u64) as u32) as i32), to_integer(at(vector_prefix, a)), to_integer(at(vector_prefix, b)))) by { rewrite(to_integer(b), truncating_remainder(to_integer(at(vector_prefix, b)) + to_integer((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) * to_integer(at(vector_prefix, a)), 65521)); rewrite(to_integer(a_vec.0[1]), truncating_remainder(to_integer(at(vector_prefix, a_vec.0[1])), 65521)); rewrite(to_integer(a_vec.0[2]), truncating_remainder(to_integer(at(vector_prefix, a_vec.0[2])), 65521)); rewrite(to_integer(a_vec.0[3]), truncating_remainder(to_integer(at(vector_prefix, a_vec.0[3])), 65521)); rewrite(to_integer(b_vec.0[0]), truncating_remainder(to_integer(at(vector_prefix, b_vec.0[0])), 65521)); rewrite(to_integer(b_vec.0[1]), truncating_remainder(to_integer(at(vector_prefix, b_vec.0[1])), 65521)); rewrite(to_integer(b_vec.0[2]), truncating_remainder(to_integer(at(vector_prefix, b_vec.0[2])), 65521)); rewrite(to_integer(b_vec.0[3]), truncating_remainder(to_integer(at(vector_prefix, b_vec.0[3])), 65521)); apply(integer::equal_substitute(truncating_remainder(adler_lane_b(to_integer(at(vector_prefix, b)) + to_integer((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) * to_integer(at(vector_prefix, a)), to_integer(at(vector_prefix, a_vec.0[1])), to_integer(at(vector_prefix, a_vec.0[2])), to_integer(at(vector_prefix, a_vec.0[3])), to_integer(at(vector_prefix, b_vec.0[0])), to_integer(at(vector_prefix, b_vec.0[1])), to_integer(at(vector_prefix, b_vec.0[2])), to_integer(at(vector_prefix, b_vec.0[3]))), 65521), truncating_remainder(adler_lane_b(to_integer(at(vector_prefix, b)) + to_integer((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) * to_integer(at(vector_prefix, a)), to_integer(at(vector_prefix, a_vec.0[1])), to_integer(at(vector_prefix, a_vec.0[2])), to_integer(at(vector_prefix, a_vec.0[3])), to_integer(at(vector_prefix, b_vec.0[0])), to_integer(at(vector_prefix, b_vec.0[1])), to_integer(at(vector_prefix, b_vec.0[2])), to_integer(at(vector_prefix, b_vec.0[3]))), 65521), truncating_remainder(adler_lane_b(truncating_remainder(to_integer(at(vector_prefix, b)) + to_integer((((bytes.len() - bytes.len() % 4u64) as u32) as i32)) * to_integer(at(vector_prefix, a)), 65521), truncating_remainder(to_integer(at(vector_prefix, a_vec.0[1])), 65521), truncating_remainder(to_integer(at(vector_prefix, a_vec.0[2])), 65521), truncating_remainder(to_integer(at(vector_prefix, a_vec.0[3])), 65521), truncating_remainder(to_integer(at(vector_prefix, b_vec.0[0])), 65521), truncating_remainder(to_integer(at(vector_prefix, b_vec.0[1])), 65521), truncating_remainder(to_integer(at(vector_prefix, b_vec.0[2])), 65521), truncating_remainder(to_integer(at(vector_prefix, b_vec.0[3])), 65521)), 65521), at(vector_prefix, adler_spec_b(bytes.as_ptr(), (((bytes.len() - bytes.len() % 4u64) as u32) as i32), to_integer(at(vector_prefix, a)), to_integer(at(vector_prefix, b)))))); }
     let weighted_b = statement(15).entry;
     have truncating_remainder(adler_lane_b(to_integer(at(weighted_b, b)), to_integer(at(weighted_b, a_vec.0[1])), to_integer(at(weighted_b, a_vec.0[2])), to_integer(at(weighted_b, a_vec.0[3])), to_integer(at(weighted_b, b_vec.0[0])), to_integer(at(weighted_b, b_vec.0[1])), to_integer(at(weighted_b, b_vec.0[2])), to_integer(at(weighted_b, b_vec.0[3]))), 65521) == at(vector_prefix, adler_spec_b(bytes.as_ptr(), (((bytes.len() - bytes.len() % 4u64) as u32) as i32), to_integer(at(vector_prefix, a)), to_integer(at(vector_prefix, b))));
     step_until(statement(16).entry);
     have statement(12).call(0).result == 65521u32;
     have 65521u32 == statement(12).call(0).result by deduce(statement(12).call(0).result == 65521u32);
     have a_vec.0[0] < statement(12).call(0).result;
     have a_vec.0[0] < 65521u32 by { rewrite(65521u32, statement(12).call(0).result); close(); }
     have a_vec.0[1] < statement(12).call(0).result;
     have a_vec.0[1] < 65521u32 by { rewrite(65521u32, statement(12).call(0).result); close(); }
     have a_vec.0[2] < statement(12).call(0).result;
     have a_vec.0[2] < 65521u32 by { rewrite(65521u32, statement(12).call(0).result); close(); }
     have a_vec.0[3] < statement(12).call(0).result;
     have a_vec.0[3] < 65521u32 by { rewrite(65521u32, statement(12).call(0).result); close(); }
     have to_integer(b_vec.0[0]) == to_integer(at(weighted_b, b_vec.0[0])) * 4;
     have to_integer(at(weighted_b, b_vec.0[0])) <= 65520;
     have to_integer(b_vec.0[0]) <= 262080 by deduce(to_integer(b_vec.0[0]) == to_integer(at(weighted_b, b_vec.0[0])) * 4, to_integer(at(weighted_b, b_vec.0[0])) <= 65520);
     have to_integer(b_vec.0[1]) == to_integer(at(weighted_b, b_vec.0[1])) * 4;
     have to_integer(at(weighted_b, b_vec.0[1])) <= 65520;
     have to_integer(b_vec.0[1]) <= 262080 by deduce(to_integer(b_vec.0[1]) == to_integer(at(weighted_b, b_vec.0[1])) * 4, to_integer(at(weighted_b, b_vec.0[1])) <= 65520);
     have to_integer(b_vec.0[2]) == to_integer(at(weighted_b, b_vec.0[2])) * 4;
     have to_integer(at(weighted_b, b_vec.0[2])) <= 65520;
     have to_integer(b_vec.0[2]) <= 262080 by deduce(to_integer(b_vec.0[2]) == to_integer(at(weighted_b, b_vec.0[2])) * 4, to_integer(at(weighted_b, b_vec.0[2])) <= 65520);
     have to_integer(b_vec.0[3]) == to_integer(at(weighted_b, b_vec.0[3])) * 4;
     have to_integer(at(weighted_b, b_vec.0[3])) <= 65520;
     have to_integer(b_vec.0[3]) <= 262080 by deduce(to_integer(b_vec.0[3]) == to_integer(at(weighted_b, b_vec.0[3])) * 4, to_integer(at(weighted_b, b_vec.0[3])) <= 65520);
     let correction_b = statement(16).entry;
     have to_integer(at(correction_b, b_vec.0[1])) == to_integer(at(weighted_b, b_vec.0[1])) * 4;
     have to_integer(at(correction_b, a_vec.0[1])) == to_integer(at(weighted_b, a_vec.0[1]));
     have to_integer(at(correction_b, b_vec.0[2])) == to_integer(at(weighted_b, b_vec.0[2])) * 4;
     have to_integer(at(correction_b, a_vec.0[2])) == to_integer(at(weighted_b, a_vec.0[2]));
     have to_integer(at(correction_b, b_vec.0[3])) == to_integer(at(weighted_b, b_vec.0[3])) * 4;
     have to_integer(at(correction_b, a_vec.0[3])) == to_integer(at(weighted_b, a_vec.0[3]));
     apply(adler_recombine_lane_1(a_vec.0[1], b_vec.0[1]));
     apply(adler_recombine_lane_2(a_vec.0[2], b_vec.0[2]));
     apply(adler_recombine_lane_3(a_vec.0[3], b_vec.0[3]));
     apply(adler_recombine_difference(a_vec.0[1]));
     apply(adler_recombine_difference(a_vec.0[2]));
     have 65521u32 - a_vec.0[2] <= 4294967295u32 / 2u32 by {
      have to_integer(65521u32) <= to_integer(4294967295u32 / 2u32) by close();
      apply(integer::le_trans(to_integer(65521u32 - a_vec.0[2]), to_integer(65521u32), to_integer(4294967295u32 / 2u32)));
      apply(integer::uint32_le_of_to_integer_le(65521u32 - a_vec.0[2], 4294967295u32 / 2u32));
     }
     apply(adler_recombine_difference(a_vec.0[3]));
     have 65521u32 - a_vec.0[3] <= 4294967295u32 / 3u32 by {
      have to_integer(65521u32) <= to_integer(4294967295u32 / 3u32) by close();
      apply(integer::le_trans(to_integer(65521u32 - a_vec.0[3]), to_integer(65521u32), to_integer(4294967295u32 / 3u32)));
      apply(integer::uint32_le_of_to_integer_le(65521u32 - a_vec.0[3], 4294967295u32 / 3u32));
     }
     have to_integer(at(correction_b, b_vec.0[1]) + (65521u32 - at(correction_b, a_vec.0[1]))) == to_integer(at(correction_b, b_vec.0[1])) + (65521 - to_integer(at(correction_b, a_vec.0[1]))) * 1;
     have to_integer(at(correction_b, b_vec.0[2]) + ((65521u32 - at(correction_b, a_vec.0[2])) * 2u32)) == to_integer(at(correction_b, b_vec.0[2])) + (65521 - to_integer(at(correction_b, a_vec.0[2]))) * 2;
     have to_integer(at(correction_b, b_vec.0[3]) + ((65521u32 - at(correction_b, a_vec.0[3])) * 3u32)) == to_integer(at(correction_b, b_vec.0[3])) + (65521 - to_integer(at(correction_b, a_vec.0[3]))) * 3;
     have separate(memory(b_vec.0[1..2]), at(function.entry, memory(bytes[0u64..program::bytes.len()]))) by close();
     have separate(memory(((((b_vec as (uint8 *)) + 4) as (uint32 *)))[0..1]), at(function.entry, memory(bytes[0u64..program::bytes.len()]))) by close();
     step_until(statement(17).entry);
     have statement(16).call(0).result == 65521u32;
     have separate(memory(b_vec.0[2..3]), at(function.entry, memory(bytes[0u64..program::bytes.len()]))) by close();
     have separate(memory(((((b_vec as (uint8 *)) + 8) as (uint32 *)))[0..1]), at(function.entry, memory(bytes[0u64..program::bytes.len()]))) by close();
     step_until(statement(18).entry);
     have statement(17).call(0).result == 65521u32;
     have separate(memory(b_vec.0[3..4]), at(function.entry, memory(bytes[0u64..program::bytes.len()]))) by close();
     have separate(memory(((((b_vec as (uint8 *)) + 12) as (uint32 *)))[0..1]), at(function.entry, memory(bytes[0u64..program::bytes.len()]))) by close();
     step_until(statement(19).entry);
     have statement(18).call(0).result == 65521u32;
     step_until(loop(3).entry);
     have b_vec.0[1] == at(correction_b, b_vec.0[1]) + (65521u32 - at(correction_b, a_vec.0[1])) by close();
     have to_integer(b_vec.0[1]) == to_integer(at(correction_b, b_vec.0[1]) + (65521u32 - at(correction_b, a_vec.0[1]))) by {
      apply(adler_equal_stored_words(b_vec.0[1], at(correction_b, b_vec.0[1]) + (65521u32 - at(correction_b, a_vec.0[1]))));
     }
     have to_integer(b_vec.0[1]) == to_integer(at(weighted_b, b_vec.0[1])) * 4 + (65521 - to_integer(at(weighted_b, a_vec.0[1]))) * 1 by {
      rewrite(to_integer(b_vec.0[1]), to_integer(at(correction_b, b_vec.0[1]) + (65521u32 - at(correction_b, a_vec.0[1]))));
      rewrite(to_integer(at(correction_b, b_vec.0[1]) + (65521u32 - at(correction_b, a_vec.0[1]))), to_integer(at(correction_b, b_vec.0[1])) + (65521 - to_integer(at(correction_b, a_vec.0[1]))) * 1);
      rewrite(to_integer(at(correction_b, b_vec.0[1])), to_integer(at(weighted_b, b_vec.0[1])) * 4);
      rewrite(to_integer(at(correction_b, a_vec.0[1])), to_integer(at(weighted_b, a_vec.0[1])));
      close();
     }
     have b_vec.0[2] == at(correction_b, b_vec.0[2]) + ((65521u32 - at(correction_b, a_vec.0[2])) * 2u32) by close();
     have to_integer(b_vec.0[2]) == to_integer(at(correction_b, b_vec.0[2]) + ((65521u32 - at(correction_b, a_vec.0[2])) * 2u32)) by {
      apply(adler_equal_stored_words(b_vec.0[2], at(correction_b, b_vec.0[2]) + ((65521u32 - at(correction_b, a_vec.0[2])) * 2u32)));
     }
     have to_integer(b_vec.0[2]) == to_integer(at(weighted_b, b_vec.0[2])) * 4 + (65521 - to_integer(at(weighted_b, a_vec.0[2]))) * 2 by {
      rewrite(to_integer(b_vec.0[2]), to_integer(at(correction_b, b_vec.0[2]) + ((65521u32 - at(correction_b, a_vec.0[2])) * 2u32)));
      rewrite(to_integer(at(correction_b, b_vec.0[2]) + ((65521u32 - at(correction_b, a_vec.0[2])) * 2u32)), to_integer(at(correction_b, b_vec.0[2])) + (65521 - to_integer(at(correction_b, a_vec.0[2]))) * 2);
      rewrite(to_integer(at(correction_b, b_vec.0[2])), to_integer(at(weighted_b, b_vec.0[2])) * 4);
      rewrite(to_integer(at(correction_b, a_vec.0[2])), to_integer(at(weighted_b, a_vec.0[2])));
      close();
     }
     have b_vec.0[3] == at(correction_b, b_vec.0[3]) + ((65521u32 - at(correction_b, a_vec.0[3])) * 3u32) by close();
     have to_integer(b_vec.0[3]) == to_integer(at(correction_b, b_vec.0[3]) + ((65521u32 - at(correction_b, a_vec.0[3])) * 3u32)) by {
      apply(adler_equal_stored_words(b_vec.0[3], at(correction_b, b_vec.0[3]) + ((65521u32 - at(correction_b, a_vec.0[3])) * 3u32)));
     }
     have to_integer(b_vec.0[3]) == to_integer(at(weighted_b, b_vec.0[3])) * 4 + (65521 - to_integer(at(weighted_b, a_vec.0[3]))) * 3 by {
      rewrite(to_integer(b_vec.0[3]), to_integer(at(correction_b, b_vec.0[3]) + ((65521u32 - at(correction_b, a_vec.0[3])) * 3u32)));
      rewrite(to_integer(at(correction_b, b_vec.0[3]) + ((65521u32 - at(correction_b, a_vec.0[3])) * 3u32)), to_integer(at(correction_b, b_vec.0[3])) + (65521 - to_integer(at(correction_b, a_vec.0[3]))) * 3);
      rewrite(to_integer(at(correction_b, b_vec.0[3])), to_integer(at(weighted_b, b_vec.0[3])) * 4);
      rewrite(to_integer(at(correction_b, a_vec.0[3])), to_integer(at(weighted_b, a_vec.0[3])));
      close();
     }
     have to_integer(b_vec.0[0]) == to_integer(at(weighted_b, b_vec.0[0])) * 4;
     have a <= 65520u32 by close();
     have to_integer(a) <= to_integer(65520u32);
     step_until(loop(3).statement(0).entry);
     have av == a_vec.0[0] by close();
     have to_integer(a_vec.0[0]) <= 65520 by close();
     have to_integer(av) <= 65520 by { rewrite(av, a_vec.0[0]); close(); }
     have to_integer(a) + to_integer(av) <= 4294967295 by deduce(to_integer(a) <= 65520, to_integer(av) <= 65520);
     let small_sum_a_0 = loop(3).statement(0).entry;
     have to_integer(at(small_sum_a_0, a)) == to_integer(at(vector_prefix, a)) by close();
     have to_integer(at(small_sum_a_0, av)) == to_integer(a_vec.0[0]) by close();
     apply(integer::uint32_add_to_integer(at(small_sum_a_0, a), at(small_sum_a_0, av)));
     step_until(assignment(a, 1).entry); step();
     have a == at(small_sum_a_0, a) + at(small_sum_a_0, av) by close();
     have to_integer(a) == to_integer(at(small_sum_a_0, a)) + to_integer(at(small_sum_a_0, av)) by close();
     have to_integer(a) <= 131040 by deduce(
      to_integer(a) == to_integer(at(small_sum_a_0, a)) + to_integer(at(small_sum_a_0, av)),
      to_integer(at(small_sum_a_0, a)) <= 65520,
      to_integer(at(small_sum_a_0, av)) <= 65520
     );
     have to_integer(a) == to_integer(at(vector_prefix, a)) + to_integer(a_vec.0[0]) by deduce(
      to_integer(a) == to_integer(at(small_sum_a_0, a)) + to_integer(at(small_sum_a_0, av)),
      to_integer(at(small_sum_a_0, a)) == to_integer(at(vector_prefix, a)),
      to_integer(at(small_sum_a_0, av)) == to_integer(a_vec.0[0])
     );

     step(); step();
     step_until(loop(3).statement(0).entry);
     have av == a_vec.0[1] by close();
     have to_integer(a_vec.0[1]) <= 65520 by close();
     have to_integer(av) <= 65520 by { rewrite(av, a_vec.0[1]); close(); }
     have to_integer(a) + to_integer(av) <= 4294967295 by deduce(to_integer(a) <= 131040, to_integer(av) <= 65520);
     let small_sum_a_1 = loop(3).statement(0).entry;
     have to_integer(at(small_sum_a_1, a)) == to_integer(at(vector_prefix, a)) + to_integer(a_vec.0[0]) by close();
     have to_integer(at(small_sum_a_1, av)) == to_integer(a_vec.0[1]) by close();
     apply(integer::uint32_add_to_integer(at(small_sum_a_1, a), at(small_sum_a_1, av)));
     step_until(assignment(a, 1).entry); step();
     have a == at(small_sum_a_1, a) + at(small_sum_a_1, av) by close();
     have to_integer(a) == to_integer(at(small_sum_a_1, a)) + to_integer(at(small_sum_a_1, av)) by close();
     have to_integer(a) <= 196560 by deduce(
      to_integer(a) == to_integer(at(small_sum_a_1, a)) + to_integer(at(small_sum_a_1, av)),
      to_integer(at(small_sum_a_1, a)) <= 131040,
      to_integer(at(small_sum_a_1, av)) <= 65520
     );
     have to_integer(a) == to_integer(at(vector_prefix, a)) + to_integer(a_vec.0[0]) + to_integer(a_vec.0[1]) by {
      rewrite(to_integer(a), to_integer(at(small_sum_a_1, a)) + to_integer(at(small_sum_a_1, av)));
      rewrite(to_integer(at(small_sum_a_1, a)), to_integer(at(vector_prefix, a)) + to_integer(a_vec.0[0]));
      rewrite(to_integer(at(small_sum_a_1, av)), to_integer(a_vec.0[1]));
      close();
     }

     step(); step();
     step_until(loop(3).statement(0).entry);
     have av == a_vec.0[2] by close();
     have to_integer(a_vec.0[2]) <= 65520 by close();
     have to_integer(av) <= 65520 by { rewrite(av, a_vec.0[2]); close(); }
     have to_integer(a) + to_integer(av) <= 4294967295 by deduce(to_integer(a) <= 196560, to_integer(av) <= 65520);
     let small_sum_a_2 = loop(3).statement(0).entry;
     have to_integer(at(small_sum_a_2, a)) == to_integer(at(vector_prefix, a)) + to_integer(a_vec.0[0]) + to_integer(a_vec.0[1]) by close();
     have to_integer(at(small_sum_a_2, av)) == to_integer(a_vec.0[2]) by close();
     apply(integer::uint32_add_to_integer(at(small_sum_a_2, a), at(small_sum_a_2, av)));
     step_until(assignment(a, 1).entry); step();
     have a == at(small_sum_a_2, a) + at(small_sum_a_2, av) by close();
     have to_integer(a) == to_integer(at(small_sum_a_2, a)) + to_integer(at(small_sum_a_2, av)) by close();
     have to_integer(a) <= 262080 by deduce(
      to_integer(a) == to_integer(at(small_sum_a_2, a)) + to_integer(at(small_sum_a_2, av)),
      to_integer(at(small_sum_a_2, a)) <= 196560,
      to_integer(at(small_sum_a_2, av)) <= 65520
     );
     have to_integer(a) == to_integer(at(vector_prefix, a)) + to_integer(a_vec.0[0]) + to_integer(a_vec.0[1]) + to_integer(a_vec.0[2]) by {
      rewrite(to_integer(a), to_integer(at(small_sum_a_2, a)) + to_integer(at(small_sum_a_2, av)));
      rewrite(to_integer(at(small_sum_a_2, a)), to_integer(at(vector_prefix, a)) + to_integer(a_vec.0[0]) + to_integer(a_vec.0[1]));
      rewrite(to_integer(at(small_sum_a_2, av)), to_integer(a_vec.0[2]));
      close();
     }

     step(); step();
     step_until(loop(3).statement(0).entry);
     have av == a_vec.0[3] by close();
     have to_integer(a_vec.0[3]) <= 65520 by close();
     have to_integer(av) <= 65520 by { rewrite(av, a_vec.0[3]); close(); }
     have to_integer(a) + to_integer(av) <= 4294967295 by deduce(to_integer(a) <= 262080, to_integer(av) <= 65520);
     let small_sum_a_3 = loop(3).statement(0).entry;
     have to_integer(at(small_sum_a_3, a)) == to_integer(at(vector_prefix, a)) + to_integer(a_vec.0[0]) + to_integer(a_vec.0[1]) + to_integer(a_vec.0[2]) by close();
     have to_integer(at(small_sum_a_3, av)) == to_integer(a_vec.0[3]) by close();
     apply(integer::uint32_add_to_integer(at(small_sum_a_3, a), at(small_sum_a_3, av)));
     step_until(assignment(a, 1).entry); step();
     have a == at(small_sum_a_3, a) + at(small_sum_a_3, av) by close();
     have to_integer(a) == to_integer(at(small_sum_a_3, a)) + to_integer(at(small_sum_a_3, av)) by close();
     have to_integer(a) <= 327600 by deduce(
      to_integer(a) == to_integer(at(small_sum_a_3, a)) + to_integer(at(small_sum_a_3, av)),
      to_integer(at(small_sum_a_3, a)) <= 262080,
      to_integer(at(small_sum_a_3, av)) <= 65520
     );
     have to_integer(a) == to_integer(at(vector_prefix, a)) + to_integer(a_vec.0[0]) + to_integer(a_vec.0[1]) + to_integer(a_vec.0[2]) + to_integer(a_vec.0[3]) by {
      rewrite(to_integer(a), to_integer(at(small_sum_a_3, a)) + to_integer(at(small_sum_a_3, av)));
      rewrite(to_integer(at(small_sum_a_3, a)), to_integer(at(vector_prefix, a)) + to_integer(a_vec.0[0]) + to_integer(a_vec.0[1]) + to_integer(a_vec.0[2]));
      rewrite(to_integer(at(small_sum_a_3, av)), to_integer(a_vec.0[3]));
      deduce();
     }

     have to_integer(a) == adler_lane_a(to_integer(at(vector_prefix, a)), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3])) by { reveal(adler_lane_a(to_integer(at(vector_prefix, a)), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]))); close(); }
     have truncating_remainder(to_integer(a), 65521) == at(vector_prefix, adler_spec_a(bytes.as_ptr(), (((bytes.len() - bytes.len() % 4u64) as u32) as i32), to_integer(at(vector_prefix, a)))) by { rewrite(to_integer(a), adler_lane_a(to_integer(at(vector_prefix, a)), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3]))); deduce(truncating_remainder(adler_lane_a(to_integer(at(vector_prefix, a)), to_integer(a_vec.0[0]), to_integer(a_vec.0[1]), to_integer(a_vec.0[2]), to_integer(a_vec.0[3])), 65521) == at(vector_prefix, adler_spec_a(bytes.as_ptr(), (((bytes.len() - bytes.len() % 4u64) as u32) as i32), to_integer(at(vector_prefix, a))))); }
     step_until(loop(4).entry);
     have statement(14).call(0).result == 65521u32;
     have 65521u32 == statement(14).call(0).result by deduce(statement(14).call(0).result == 65521u32);
     have b == at(before_scalar_mod, b) % statement(14).call(0).result;
     have statement(14).call(0).result != 0u32 by { rewrite(statement(14).call(0).result, 65521u32); close(); }
     have at(before_scalar_mod, b) % statement(14).call(0).result < statement(14).call(0).result by { apply(integer::uint32_rem_lt_of_ne_zero(at(before_scalar_mod, b), statement(14).call(0).result)); }
     have b < statement(14).call(0).result by { rewrite(b, at(before_scalar_mod, b) % statement(14).call(0).result); close(); }
     have b < 65521u32 by { rewrite(65521u32, statement(14).call(0).result); close(); }
     have to_integer(b) < to_integer(65521u32);
     have to_integer(b) <= 65520 by deduce(to_integer(b) < 65521);
     have to_integer(b_vec.0[0]) <= 262080;
     step_until(loop(4).statement(0).entry);
     have bv == b_vec.0[0] by close();
     have to_integer(b_vec.0[0]) <= 262080 by close();
     have to_integer(bv) <= 262080 by { rewrite(bv, b_vec.0[0]); close(); }
     have to_integer(b) + to_integer(bv) <= 4294967295 by deduce(to_integer(b) <= 65520, to_integer(bv) <= 262080);
     let small_sum_b_0 = loop(4).statement(0).entry;
     have to_integer(at(small_sum_b_0, b)) == to_integer(at(weighted_b, b)) by close();
     have to_integer(at(small_sum_b_0, bv)) == to_integer(b_vec.0[0]) by close();
     apply(integer::uint32_add_to_integer(at(small_sum_b_0, b), at(small_sum_b_0, bv)));
     step_until(assignment(b, 5).entry); step();
     have b == at(small_sum_b_0, b) + at(small_sum_b_0, bv) by close();
     have to_integer(b) == to_integer(at(small_sum_b_0, b)) + to_integer(at(small_sum_b_0, bv)) by close();
     have to_integer(b) <= 327600 by deduce(
      to_integer(b) == to_integer(at(small_sum_b_0, b)) + to_integer(at(small_sum_b_0, bv)),
      to_integer(at(small_sum_b_0, b)) <= 65520,
      to_integer(at(small_sum_b_0, bv)) <= 262080
     );
     have to_integer(b) == to_integer(at(weighted_b, b)) + to_integer(b_vec.0[0]) by deduce(
      to_integer(b) == to_integer(at(small_sum_b_0, b)) + to_integer(at(small_sum_b_0, bv)),
      to_integer(at(small_sum_b_0, b)) == to_integer(at(weighted_b, b)),
      to_integer(at(small_sum_b_0, bv)) == to_integer(b_vec.0[0])
     );

     step(); step();
     step_until(loop(4).statement(0).entry);
     have bv == b_vec.0[1] by close();
     have to_integer(b_vec.0[1]) <= 327601 by close();
     have to_integer(bv) <= 327601 by { rewrite(bv, b_vec.0[1]); close(); }
     have to_integer(b) + to_integer(bv) <= 4294967295 by deduce(to_integer(b) <= 327600, to_integer(bv) <= 327601);
     let small_sum_b_1 = loop(4).statement(0).entry;
     have to_integer(at(small_sum_b_1, b)) == to_integer(at(weighted_b, b)) + to_integer(b_vec.0[0]) by close();
     have to_integer(at(small_sum_b_1, bv)) == to_integer(b_vec.0[1]) by close();
     apply(integer::uint32_add_to_integer(at(small_sum_b_1, b), at(small_sum_b_1, bv)));
     step_until(assignment(b, 5).entry); step();
     have b == at(small_sum_b_1, b) + at(small_sum_b_1, bv) by close();
     have to_integer(b) == to_integer(at(small_sum_b_1, b)) + to_integer(at(small_sum_b_1, bv)) by close();
     have to_integer(b) <= 655201 by deduce(
      to_integer(b) == to_integer(at(small_sum_b_1, b)) + to_integer(at(small_sum_b_1, bv)),
      to_integer(at(small_sum_b_1, b)) <= 327600,
      to_integer(at(small_sum_b_1, bv)) <= 327601
     );
     have to_integer(b) == to_integer(at(weighted_b, b)) + to_integer(b_vec.0[0]) + to_integer(b_vec.0[1]) by {
      rewrite(to_integer(b), to_integer(at(small_sum_b_1, b)) + to_integer(at(small_sum_b_1, bv)));
      rewrite(to_integer(at(small_sum_b_1, b)), to_integer(at(weighted_b, b)) + to_integer(b_vec.0[0]));
      rewrite(to_integer(at(small_sum_b_1, bv)), to_integer(b_vec.0[1]));
      close();
     }

     step(); step();
     step_until(loop(4).statement(0).entry);
     have bv == b_vec.0[2] by close();
     have to_integer(b_vec.0[2]) <= 393122 by close();
     have to_integer(bv) <= 393122 by { rewrite(bv, b_vec.0[2]); close(); }
     have to_integer(b) + to_integer(bv) <= 4294967295 by deduce(to_integer(b) <= 655201, to_integer(bv) <= 393122);
     let small_sum_b_2 = loop(4).statement(0).entry;
     have to_integer(at(small_sum_b_2, b)) == to_integer(at(weighted_b, b)) + to_integer(b_vec.0[0]) + to_integer(b_vec.0[1]) by close();
     have to_integer(at(small_sum_b_2, bv)) == to_integer(b_vec.0[2]) by close();
     apply(integer::uint32_add_to_integer(at(small_sum_b_2, b), at(small_sum_b_2, bv)));
     step_until(assignment(b, 5).entry); step();
     have b == at(small_sum_b_2, b) + at(small_sum_b_2, bv) by close();
     have to_integer(b) == to_integer(at(small_sum_b_2, b)) + to_integer(at(small_sum_b_2, bv)) by close();
     have to_integer(b) <= 1048323 by deduce(
      to_integer(b) == to_integer(at(small_sum_b_2, b)) + to_integer(at(small_sum_b_2, bv)),
      to_integer(at(small_sum_b_2, b)) <= 655201,
      to_integer(at(small_sum_b_2, bv)) <= 393122
     );
     have to_integer(b) == to_integer(at(weighted_b, b)) + to_integer(b_vec.0[0]) + to_integer(b_vec.0[1]) + to_integer(b_vec.0[2]) by {
      rewrite(to_integer(b), to_integer(at(small_sum_b_2, b)) + to_integer(at(small_sum_b_2, bv)));
      rewrite(to_integer(at(small_sum_b_2, b)), to_integer(at(weighted_b, b)) + to_integer(b_vec.0[0]) + to_integer(b_vec.0[1]));
      rewrite(to_integer(at(small_sum_b_2, bv)), to_integer(b_vec.0[2]));
      close();
     }

     step(); step();
     step_until(loop(4).statement(0).entry);
     have bv == b_vec.0[3] by close();
     have to_integer(b_vec.0[3]) <= 458643 by close();
     have to_integer(bv) <= 458643 by { rewrite(bv, b_vec.0[3]); close(); }
     have to_integer(b) + to_integer(bv) <= 4294967295 by deduce(to_integer(b) <= 1048323, to_integer(bv) <= 458643);
     let small_sum_b_3 = loop(4).statement(0).entry;
     have to_integer(at(small_sum_b_3, b)) == to_integer(at(weighted_b, b)) + to_integer(b_vec.0[0]) + to_integer(b_vec.0[1]) + to_integer(b_vec.0[2]) by close();
     have to_integer(at(small_sum_b_3, bv)) == to_integer(b_vec.0[3]) by close();
     apply(integer::uint32_add_to_integer(at(small_sum_b_3, b), at(small_sum_b_3, bv)));
     step_until(assignment(b, 5).entry); step();
     have b == at(small_sum_b_3, b) + at(small_sum_b_3, bv) by close();
     have to_integer(b) == to_integer(at(small_sum_b_3, b)) + to_integer(at(small_sum_b_3, bv)) by close();
     have to_integer(b) <= 1506966 by deduce(
      to_integer(b) == to_integer(at(small_sum_b_3, b)) + to_integer(at(small_sum_b_3, bv)),
      to_integer(at(small_sum_b_3, b)) <= 1048323,
      to_integer(at(small_sum_b_3, bv)) <= 458643
     );
     have to_integer(b) == to_integer(at(weighted_b, b)) + to_integer(b_vec.0[0]) + to_integer(b_vec.0[1]) + to_integer(b_vec.0[2]) + to_integer(b_vec.0[3]) by {
      rewrite(to_integer(b), to_integer(at(small_sum_b_3, b)) + to_integer(at(small_sum_b_3, bv)));
      rewrite(to_integer(at(small_sum_b_3, b)), to_integer(at(weighted_b, b)) + to_integer(b_vec.0[0]) + to_integer(b_vec.0[1]) + to_integer(b_vec.0[2]));
      rewrite(to_integer(at(small_sum_b_3, bv)), to_integer(b_vec.0[3]));
      close();
     }

     step(); step();
     have backing_length == old(bytes.len()) by close();
     have remainder.len() == backing_length % 4u64 by close();
     apply(adler_small_tail_metadata(backing_length));
     have remainder.len() <= 3u64 by { rewrite(remainder.len(), backing_length % 4u64); close(); }
     have remainder.len() <= 2147483647u64 by deduce(remainder.len() <= 3u64);
     have to_integer(b) == adler_lane_b(to_integer(at(weighted_b, b)), to_integer(at(weighted_b, a_vec.0[1])), to_integer(at(weighted_b, a_vec.0[2])), to_integer(at(weighted_b, a_vec.0[3])), to_integer(at(weighted_b, b_vec.0[0])), to_integer(at(weighted_b, b_vec.0[1])), to_integer(at(weighted_b, b_vec.0[2])), to_integer(at(weighted_b, b_vec.0[3]))) by {
       apply(adler_recombined_lane_b(
           to_integer(b),
           to_integer(at(weighted_b, b)),
           to_integer(at(weighted_b, a_vec.0[1])),
           to_integer(at(weighted_b, a_vec.0[2])),
           to_integer(at(weighted_b, a_vec.0[3])),
           to_integer(at(weighted_b, b_vec.0[0])),
           to_integer(at(weighted_b, b_vec.0[1])),
           to_integer(at(weighted_b, b_vec.0[2])),
           to_integer(at(weighted_b, b_vec.0[3])),
           to_integer(b_vec.0[0]),
           to_integer(b_vec.0[1]),
           to_integer(b_vec.0[2]),
           to_integer(b_vec.0[3])
       ));
     }
     have truncating_remainder(to_integer(b), 65521) == at(vector_prefix, adler_spec_b(bytes.as_ptr(), (((bytes.len() - bytes.len() % 4u64) as u32) as i32), to_integer(at(vector_prefix, a)), to_integer(at(vector_prefix, b)))) by { rewrite(to_integer(b), adler_lane_b(to_integer(at(weighted_b, b)), to_integer(at(weighted_b, a_vec.0[1])), to_integer(at(weighted_b, a_vec.0[2])), to_integer(at(weighted_b, a_vec.0[3])), to_integer(at(weighted_b, b_vec.0[0])), to_integer(at(weighted_b, b_vec.0[1])), to_integer(at(weighted_b, b_vec.0[2])), to_integer(at(weighted_b, b_vec.0[3])))); deduce(truncating_remainder(adler_lane_b(to_integer(at(weighted_b, b)), to_integer(at(weighted_b, a_vec.0[1])), to_integer(at(weighted_b, a_vec.0[2])), to_integer(at(weighted_b, a_vec.0[3])), to_integer(at(weighted_b, b_vec.0[0])), to_integer(at(weighted_b, b_vec.0[1])), to_integer(at(weighted_b, b_vec.0[2])), to_integer(at(weighted_b, b_vec.0[3]))), 65521) == at(vector_prefix, adler_spec_b(bytes.as_ptr(), (((bytes.len() - bytes.len() % 4u64) as u32) as i32), to_integer(at(vector_prefix, a)), to_integer(at(vector_prefix, b))))); }
     step_until(loop(5).entry);
     have to_integer(backing_length - backing_length % 4u64) <= to_integer(backing_length) by deduce(backing_length - backing_length % 4u64 <= backing_length, to_integer(backing_length - backing_length % 4u64) == to_integer(backing_length) - to_integer(backing_length % 4u64));
     apply(adler_small_prefix_within_full(backing_length));
     apply(adler_small_signed_tail(backing_length));
     apply(adler_small_tail_indices(backing_length));
     have ((remainder.len() as u32) as i32) == (((backing_length % 4u64) as u32) as i32) by { rewrite(remainder.len(), backing_length % 4u64); deduce(); }
     have 0 <= ((remainder.len() as u32) as i32) by { rewrite(((remainder.len() as u32) as i32), (((backing_length % 4u64) as u32) as i32)); close(); }
     have ((remainder.len() as u32) as i32) <= 3 by { rewrite(((remainder.len() as u32) as i32), (((backing_length % 4u64) as u32) as i32)); close(); }
     have ((remainder.len() as u32) as i32) <= ((backing_length as u32) as i32) by { rewrite(((remainder.len() as u32) as i32), (((backing_length % 4u64) as u32) as i32)); close(); }
     have ((backing_length as u32) as i32) - ((remainder.len() as u32) as i32) == (((backing_length - backing_length % 4u64) as u32) as i32) by { rewrite(((remainder.len() as u32) as i32), (((backing_length % 4u64) as u32) as i32)); have 0 <= (((backing_length % 4u64) as u32) as i32) by close(); have 0 <= ((backing_length as u32) as i32) by close(); have ((backing_length as u32) as i32) <= 22207 by close(); have to_integer(((backing_length as u32) as i32) - (((backing_length % 4u64) as u32) as i32)) == to_integer(((backing_length as u32) as i32)) - to_integer((((backing_length % 4u64) as u32) as i32)) by deduce(0 <= (((backing_length % 4u64) as u32) as i32), (((backing_length % 4u64) as u32) as i32) <= ((backing_length as u32) as i32), 0 <= ((backing_length as u32) as i32), ((backing_length as u32) as i32) <= 22207); deduce(to_integer(((backing_length as u32) as i32) - (((backing_length % 4u64) as u32) as i32)) == to_integer(((backing_length as u32) as i32)) - to_integer((((backing_length % 4u64) as u32) as i32)), to_integer(((backing_length as u32) as i32) - (((backing_length % 4u64) as u32) as i32)) == to_integer((((backing_length - backing_length % 4u64) as u32) as i32))); }
      have loop(5).iter.len() == remainder.len();
      have ((loop(5).iter.len() as u32) as i32) == ((remainder.len() as u32) as i32) by { rewrite(loop(5).iter.len(), remainder.len()); close(); }
      have remainder.len() <= 3u64 by { rewrite(remainder.len(), backing_length % 4u64); close(); }
      have remainder.len() <= backing_length by { rewrite(remainder.len(), backing_length % 4u64); close(); }
      have loop(5).iter.len() <= remainder.len() by { rewrite(loop(5).iter.len(), remainder.len()); close(); }
     have 0 <= ((loop(5).iter.len() as u32) as i32) and ((loop(5).iter.len() as u32) as i32) <= ((remainder.len() as u32) as i32) by { rewrite(((loop(5).iter.len() as u32) as i32), ((remainder.len() as u32) as i32)); all { 0 <= ((remainder.len() as u32) as i32) => { close(); } ((remainder.len() as u32) as i32) <= ((remainder.len() as u32) as i32) => { deduce(); } } }
      have (loop(5).iter.as_slice().as_ptr() as Pointer) == (remainder.as_ptr() as Pointer) by close();
      have loop(5).iter.as_slice().as_ptr() == remainder.as_ptr() by deduce(
       (loop(5).iter.as_slice().as_ptr() as Pointer) == (remainder.as_ptr() as Pointer)
      );
      have remainder.as_ptr() == bytes.as_ptr() + (backing_length - backing_length % 4u64) by close();
      have backing_length - loop(5).iter.len() == backing_length - backing_length % 4u64 by { rewrite(loop(5).iter.len(), remainder.len()); rewrite(remainder.len(), backing_length % 4u64); close(); }
      have loop(5).iter.as_slice().as_ptr() == bytes.as_ptr() + (backing_length - backing_length % 4u64) by { rewrite(loop(5).iter.as_slice().as_ptr(), remainder.as_ptr()); close(); }
     have adler_tail_consumed(((remainder.len() as u32) as i32), ((loop(5).iter.len() as u32) as i32)) == 0 by { reveal(adler_tail_consumed(((remainder.len() as u32) as i32), ((loop(5).iter.len() as u32) as i32))); rewrite(adler_tail_consumed(((remainder.len() as u32) as i32), ((loop(5).iter.len() as u32) as i32)), to_integer(((remainder.len() as u32) as i32)) - to_integer(((loop(5).iter.len() as u32) as i32))); rewrite(((loop(5).iter.len() as u32) as i32), ((remainder.len() as u32) as i32)); deduce(); }
     have adler_tail_a_ceiling(0) == 327600 by { reveal(adler_tail_a_ceiling(0)); rewrite(adler_tail_a_ceiling(0), 327600 + 255 * 0); deduce(); }
     have adler_tail_b_ceiling(0) == 1506966 by { reveal(adler_tail_b_ceiling(0)); rewrite(adler_tail_b_ceiling(0), 1506966 + 328365 * 0); deduce(); }
     have 0 <= to_integer(a);
     have to_integer(a) <= 4294967295;
     have 0 <= to_integer(b);
     have to_integer(b) <= 4294967295;
     have to_integer(a) <= adler_tail_a_ceiling(adler_tail_consumed(((remainder.len() as u32) as i32), ((loop(5).iter.len() as u32) as i32))) by { rewrite(adler_tail_consumed(((remainder.len() as u32) as i32), ((loop(5).iter.len() as u32) as i32)), 0); rewrite(adler_tail_a_ceiling(0), 327600); close(); }
     have to_integer(b) <= adler_tail_b_ceiling(adler_tail_consumed(((remainder.len() as u32) as i32), ((loop(5).iter.len() as u32) as i32))) by { rewrite(adler_tail_consumed(((remainder.len() as u32) as i32), ((loop(5).iter.len() as u32) as i32)), 0); rewrite(adler_tail_b_ceiling(0), 1506966); close(); }
     have old(to_integer((self.a as u32))) == to_integer(at(vector_prefix, a));
     have old(to_integer((self.b as u32))) == to_integer(at(vector_prefix, b));
     have 0 <= to_integer((old((self.a as u32))));
     have to_integer((old((self.a as u32)))) <= 4294967295;
     have to_integer((old((self.a as u32)))) <= to_integer(65520u32);
     have ((loop(5).iter.len() as u32) as i32) <= ((backing_length as u32) as i32) by deduce(((loop(5).iter.len() as u32) as i32) == ((remainder.len() as u32) as i32), ((remainder.len() as u32) as i32) <= ((backing_length as u32) as i32));
     have defined((((backing_length as u32) as i32)) - (((loop(5).iter.len() as u32) as i32)));
     have (((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)) == (((backing_length - backing_length % 4u64) as u32) as i32) by { rewrite(((loop(5).iter.len() as u32) as i32), ((remainder.len() as u32) as i32)); close(); }
     have 0 <= old(to_integer((self.a as u32))) by close();
     have old(to_integer((self.a as u32))) <= 65520 by close();
     have 0 <= to_integer((at(vector_prefix, b)));
     have to_integer((at(vector_prefix, b))) <= 4294967295;
     have exists (n: int32) { n == (((backing_length - backing_length % 4u64) as u32) as i32) } by { witness((((backing_length - backing_length % 4u64) as u32) as i32)); close(); }
     let tail_prefix_count = obtain(exists (n: int32) { n == (((backing_length - backing_length % 4u64) as u32) as i32) });
     have (((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)) == tail_prefix_count by close();
     have tail_prefix_count == at(vector_prefix, (((bytes.len() - bytes.len() % 4u64) as u32) as i32)) by close();
     have 0 <= tail_prefix_count by close();
     have forall (k: int32) { 0 <= k and k < tail_prefix_count implies bytes[k] == at(vector_prefix, bytes[k]) } by close();
     have forall (k: int32) { 0 <= k and k < ((backing_length as u32) as i32) implies bytes[k] == at(vector_prefix, bytes[k]) } by close();
     have forall (k: int32) { 0 <= k and k < ((backing_length as u32) as i32) implies bytes[k] == old(bytes[k]) } by {
      intro() {
       intro() {
        have bytes[k] == at(vector_prefix, bytes[k]) by close();
        instantiate(forall (i: int32) { 0 <= i and i < ((backing_length as u32) as i32) implies at(vector_prefix, bytes[i]) == old(bytes[i]) }, k);
        have at(vector_prefix, bytes[k]) == old(bytes[k]) by deduce(
         0 <= k,
         k < ((backing_length as u32) as i32),
         0 <= k and k < ((backing_length as u32) as i32) implies at(vector_prefix, bytes[k]) == old(bytes[k])
        );
        deduce(bytes[k] == at(vector_prefix, bytes[k]), at(vector_prefix, bytes[k]) == old(bytes[k]));
       }
      }
     }
     apply(adler_spec_extensional(bytes.as_ptr(), at(vector_prefix, bytes.as_ptr()), tail_prefix_count, old(to_integer((self.a as u32))), old(to_integer((self.b as u32)))));
     have adler_spec_a(bytes.as_ptr(), tail_prefix_count, old(to_integer((self.a as u32)))) == at(vector_prefix, adler_spec_a(bytes.as_ptr(), tail_prefix_count, to_integer(a))) by close();
     have truncating_remainder(to_integer(a), 65521) == adler_spec_a(bytes.as_ptr(), (((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)), old(to_integer((self.a as u32)))) by {
      rewrite((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)), tail_prefix_count);
      rewrite(adler_spec_a(bytes.as_ptr(), tail_prefix_count, old(to_integer((self.a as u32)))), at(vector_prefix, adler_spec_a(bytes.as_ptr(), tail_prefix_count, to_integer(a))));
      rewrite(tail_prefix_count, at(vector_prefix, (((bytes.len() - bytes.len() % 4u64) as u32) as i32)));
      close();
     }
     have adler_spec_b(bytes.as_ptr(), tail_prefix_count, old(to_integer((self.a as u32))), old(to_integer((self.b as u32)))) == at(vector_prefix, adler_spec_b(bytes.as_ptr(), tail_prefix_count, to_integer(a), to_integer(b))) by close();
     have truncating_remainder(to_integer(b), 65521) == adler_spec_b(bytes.as_ptr(), (((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)), old(to_integer((self.a as u32))), old(to_integer((self.b as u32)))) by {
      rewrite((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)), tail_prefix_count);
      rewrite(adler_spec_b(bytes.as_ptr(), tail_prefix_count, old(to_integer((self.a as u32))), old(to_integer((self.b as u32)))), at(vector_prefix, adler_spec_b(bytes.as_ptr(), tail_prefix_count, to_integer(a), to_integer(b))));
      rewrite(tail_prefix_count, at(vector_prefix, (((bytes.len() - bytes.len() % 4u64) as u32) as i32)));
      close();
     }
     have bytes.len() + remainder.len() <= old(bytes.len()) by deduce(bytes.len() + remainder.len() == backing_length, backing_length == old(bytes.len()));
     loop {
      decreases loop(5).iter.len();
      views bytes[0u64..(bytes.len() + remainder.len())];
      invariant backing_length == old(bytes.len());
      invariant bytes.len() + remainder.len() <= old(bytes.len());
      invariant backing_length <= 22207u64;
      invariant bytes.len() == backing_length - backing_length % 4u64;
      invariant bytes.len() + remainder.len() == backing_length;
      invariant bytes.as_ptr() == old(bytes.as_ptr());
      invariant forall (k: int32) { 0 <= k and k < ((backing_length as u32) as i32) implies bytes[k] == old(bytes[k]) };
      invariant 0 <= ((remainder.len() as u32) as i32) and ((remainder.len() as u32) as i32) <= 3;
      invariant ((remainder.len() as u32) as i32) <= ((backing_length as u32) as i32);
      invariant 0 <= ((backing_length as u32) as i32) and ((backing_length as u32) as i32) <= 22207;
      invariant 0 <= ((loop(5).iter.len() as u32) as i32) and ((loop(5).iter.len() as u32) as i32) <= ((remainder.len() as u32) as i32);
       invariant remainder.len() <= 3u64;
       invariant remainder.len() <= backing_length;
       invariant loop(5).iter.len() <= remainder.len();
       invariant loop(5).iter.as_slice().as_ptr() == bytes.as_ptr() + (backing_length - loop(5).iter.len());
      invariant defined((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)));
      invariant 0 <= old(to_integer((self.a as u32))) and old(to_integer((self.a as u32))) <= 65520;
      invariant 0 <= old(to_integer((self.b as u32)));
      invariant truncating_remainder(to_integer(a), 65521) == adler_spec_a(bytes.as_ptr(), (((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)), old(to_integer((self.a as u32))));
      invariant truncating_remainder(to_integer(b), 65521) == adler_spec_b(bytes.as_ptr(), (((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)), old(to_integer((self.a as u32))), old(to_integer((self.b as u32))));
      invariant 0 <= to_integer(a) and to_integer(a) <= adler_tail_a_ceiling(adler_tail_consumed(((remainder.len() as u32) as i32), ((loop(5).iter.len() as u32) as i32)));
      invariant 0 <= to_integer(b) and to_integer(b) <= adler_tail_b_ceiling(adler_tail_consumed(((remainder.len() as u32) as i32), ((loop(5).iter.len() as u32) as i32)));
      maintain by {
        have 0u64 < loop(5).iter.len();
        have 1u64 <= loop(5).iter.len() by deduce(0u64 < loop(5).iter.len());
        have loop(5).iter.len() <= 22208u64 by deduce(loop(5).iter.len() <= remainder.len(), remainder.len() <= 3u64);
        apply(adler_count_tail_step(loop(5).iter.len()));
        have 0 < ((loop(5).iter.len() as u32) as i32) by deduce(1 <= ((loop(5).iter.len() as u32) as i32));
       have 1 <= ((loop(5).iter.len() as u32) as i32) by deduce(0 < ((loop(5).iter.len() as u32) as i32));
       have 0 <= ((loop(5).iter.len() as u32) as i32) - 1 by deduce(0 < ((loop(5).iter.len() as u32) as i32));
       have (((loop(5).iter.len() as u32) as i32)) - 1 <= (((remainder.len() as u32) as i32));
       let tail_head = loop(5).head;
       have 1 <= at(tail_head, ((loop(5).iter.len() as u32) as i32));
       have at(tail_head, ((loop(5).iter.len() as u32) as i32)) <= ((remainder.len() as u32) as i32);
       have at(tail_head, ((loop(5).iter.len() as u32) as i32)) <= ((backing_length as u32) as i32) by deduce(at(tail_head, ((loop(5).iter.len() as u32) as i32)) <= ((remainder.len() as u32) as i32), ((remainder.len() as u32) as i32) <= ((backing_length as u32) as i32));
       have to_integer(a) <= adler_tail_a_ceiling(adler_tail_consumed(((remainder.len() as u32) as i32), at(tail_head, ((loop(5).iter.len() as u32) as i32))));
       have to_integer(b) <= adler_tail_b_ceiling(adler_tail_consumed(((remainder.len() as u32) as i32), at(tail_head, ((loop(5).iter.len() as u32) as i32))));
        have 1u64 <= at(tail_head, loop(5).iter.len());
        have at(tail_head, loop(5).iter.len()) <= remainder.len();
        have backing_length - at(tail_head, loop(5).iter.len()) < backing_length by deduce(1u64 <= at(tail_head, loop(5).iter.len()), at(tail_head, loop(5).iter.len()) <= remainder.len(), remainder.len() <= backing_length);
       have truncating_remainder(to_integer(at(tail_head, a)), 65521) == adler_spec_a(bytes.as_ptr(), (((backing_length as u32) as i32) - at(tail_head, ((loop(5).iter.len() as u32) as i32))), old(to_integer((self.a as u32))));
       have truncating_remainder(to_integer(at(tail_head, b)), 65521) == adler_spec_b(bytes.as_ptr(), (((backing_length as u32) as i32) - at(tail_head, ((loop(5).iter.len() as u32) as i32))), old(to_integer((self.a as u32))), old(to_integer((self.b as u32))));
       apply(adler_tail_read_offset(backing_length - backing_length % 4u64, backing_length, remainder.len(), loop(5).iter.len()));
       have at(tail_head, loop(5).iter.as_slice().as_ptr()) == bytes.as_ptr() + (backing_length - at(tail_head, loop(5).iter.len())) by close();
       step_until(loop(5).statement(0).entry);
       have loop(5).iter.len() == at(tail_head, loop(5).iter.len()) - 1u64;
       have at(tail_head, loop(5).iter.len()) <= 2147483647u64 by deduce(at(tail_head, loop(5).iter.len()) <= remainder.len(), remainder.len() <= 3u64);
       have loop(5).iter.len() <= 2147483647u64 by deduce(loop(5).iter.len() == at(tail_head, loop(5).iter.len()) - 1u64, 1u64 <= at(tail_head, loop(5).iter.len()), at(tail_head, loop(5).iter.len()) <= 2147483647u64);
       apply(adler_index_observation(at(tail_head, loop(5).iter.len())));
       apply(adler_index_observation(loop(5).iter.len()));
       apply(adler_count_nonincreasing(at(tail_head, loop(5).iter.len()), loop(5).iter.len(), 1u64));
       apply(integer::uint64_le_of_to_integer_le(loop(5).iter.len(), at(tail_head, loop(5).iter.len())));
       apply(adler_signed_count_decrease(at(tail_head, loop(5).iter.len()), loop(5).iter.len(), 1u64));
       have defined(at(tail_head, ((loop(5).iter.len() as u32) as i32)) - 1) by close();
       apply(integer::int32_subtract_to_integer(at(tail_head, ((loop(5).iter.len() as u32) as i32)), 1));
       have ((loop(5).iter.len() as u32) as i32) == at(tail_head, ((loop(5).iter.len() as u32) as i32)) - 1 by deduce(
        to_integer(((loop(5).iter.len() as u32) as i32)) == to_integer(at(tail_head, ((loop(5).iter.len() as u32) as i32))) - 1,
        to_integer(at(tail_head, ((loop(5).iter.len() as u32) as i32)) - 1) == to_integer(at(tail_head, ((loop(5).iter.len() as u32) as i32))) - 1
       );
       have loop(5).iter.len() <= backing_length by deduce(loop(5).iter.len() == at(tail_head, loop(5).iter.len()) - 1u64, 1u64 <= at(tail_head, loop(5).iter.len()), at(tail_head, loop(5).iter.len()) <= remainder.len(), remainder.len() <= backing_length);
       have 1u64 <= backing_length - loop(5).iter.len() by deduce(loop(5).iter.len() == at(tail_head, loop(5).iter.len()) - 1u64, 1u64 <= at(tail_head, loop(5).iter.len()), at(tail_head, loop(5).iter.len()) <= remainder.len(), remainder.len() <= backing_length);
       have 0 <= ((loop(5).iter.len() as u32) as i32) by {
         rewrite(((loop(5).iter.len() as u32) as i32), at(tail_head, ((loop(5).iter.len() as u32) as i32)) - 1);
         have 0 < at(tail_head, ((loop(5).iter.len() as u32) as i32)) by deduce(1 <= at(tail_head, ((loop(5).iter.len() as u32) as i32)));
         apply(click::integer::int32_sub_one_nonneg_of_pos(at(tail_head, ((loop(5).iter.len() as u32) as i32))));
         close();
       }
       have at(tail_head, ((loop(5).iter.len() as u32) as i32)) - 1 <= ((backing_length as u32) as i32) by deduce(1 <= at(tail_head, ((loop(5).iter.len() as u32) as i32)), at(tail_head, ((loop(5).iter.len() as u32) as i32)) <= ((backing_length as u32) as i32));
       have ((loop(5).iter.len() as u32) as i32) <= ((backing_length as u32) as i32) by { rewrite(((loop(5).iter.len() as u32) as i32), at(tail_head, ((loop(5).iter.len() as u32) as i32)) - 1); close(); }
       have defined((((backing_length as u32) as i32)) - (((loop(5).iter.len() as u32) as i32))) by {
        apply(integer::int32_sub_defined_of_nonneg_of_le(((backing_length as u32) as i32), ((loop(5).iter.len() as u32) as i32)));
        close();
       }
       apply(adler_tail_index_after_next(((backing_length as u32) as i32), at(tail_head, ((loop(5).iter.len() as u32) as i32)), ((loop(5).iter.len() as u32) as i32)));
       apply(integer::int32_subtract_to_integer(((backing_length as u32) as i32), ((loop(5).iter.len() as u32) as i32)));
       have backing_length - loop(5).iter.len() - 1u64 == backing_length - at(tail_head, loop(5).iter.len()) by deduce(loop(5).iter.len() == at(tail_head, loop(5).iter.len()) - 1u64, 1u64 <= at(tail_head, loop(5).iter.len()), at(tail_head, loop(5).iter.len()) <= remainder.len(), remainder.len() <= backing_length);
       apply(integer::uint64_subtract_to_integer(backing_length, loop(5).iter.len()));
       have at(tail_head, loop(5).iter.len()) <= backing_length by deduce(at(tail_head, loop(5).iter.len()) <= remainder.len(), remainder.len() <= backing_length);
       apply(integer::uint64_subtract_to_integer(backing_length, at(tail_head, loop(5).iter.len())));
       have to_integer(1u64) <= to_integer(backing_length - loop(5).iter.len()) by deduce(to_integer(backing_length - loop(5).iter.len()) == to_integer(backing_length) - to_integer(loop(5).iter.len()), 1u64 <= backing_length - loop(5).iter.len());
       apply(integer::uint64_subtract_to_integer(backing_length - loop(5).iter.len(), 1u64));
       have to_integer(backing_length - loop(5).iter.len() - 1u64) == to_integer(backing_length - at(tail_head, loop(5).iter.len())) by deduce(to_integer(backing_length - loop(5).iter.len()) == to_integer(backing_length) - to_integer(loop(5).iter.len()), to_integer(backing_length - at(tail_head, loop(5).iter.len())) == to_integer(backing_length) - to_integer(at(tail_head, loop(5).iter.len())), to_integer(backing_length - loop(5).iter.len() - 1u64) == to_integer(backing_length - loop(5).iter.len()) - to_integer(1u64), loop(5).iter.len() == at(tail_head, loop(5).iter.len()) - 1u64);
       have at(tail_head, loop(5).iter.as_slice().as_ptr()) == bytes.as_ptr() + (backing_length - loop(5).iter.len() - 1u64) by deduce(at(tail_head, loop(5).iter.as_slice().as_ptr()) == bytes.as_ptr() + (backing_length - at(tail_head, loop(5).iter.len())), to_integer(backing_length - loop(5).iter.len() - 1u64) == to_integer(backing_length - at(tail_head, loop(5).iter.len())));
       apply(adler_count_previous_byte_observation(bytes.as_ptr(), backing_length, loop(5).iter.len()));
       have (byte as u32) == (at(tail_head, loop(5).iter.as_slice()[0]) as u32);
       apply(adler_helper_byte_observation(at(tail_head, loop(5).iter.as_slice()[0])));
       have at(tail_head, loop(5).iter.as_slice()[0]) == (at(tail_head, loop(5).iter.as_slice().as_ptr()))[0] by close();
       apply(adler_equal_byte_read(at(tail_head, loop(5).iter.as_slice().as_ptr()), bytes.as_ptr() + (backing_length - loop(5).iter.len() - 1u64), 0));
       have to_integer(byte as u32) == to_integer(((bytes.as_ptr() + (backing_length - loop(5).iter.len() - 1u64))[0] as i32)) by {
        rewrite((byte as u32), (at(tail_head, loop(5).iter.as_slice()[0]) as u32));
        rewrite(to_integer((at(tail_head, loop(5).iter.as_slice()[0]) as u32)), to_integer((at(tail_head, loop(5).iter.as_slice()[0]) as i32)));
        rewrite((at(tail_head, loop(5).iter.as_slice().as_ptr()))[0], (bytes.as_ptr() + (backing_length - loop(5).iter.len() - 1u64))[0]);
        close();
       }
       have to_integer(byte as u32) == to_integer((bytes[((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)) - 1)] as i32)) by {
        rewrite(to_integer(byte as u32), to_integer(((bytes.as_ptr() + (backing_length - loop(5).iter.len() - 1u64))[0] as i32)));
        deduce(to_integer(((bytes.as_ptr() + (backing_length - loop(5).iter.len() - 1u64))[0] as i32)) == to_integer((bytes[((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)) - 1)] as i32)));
       }
       have truncating_remainder(to_integer(a), 65521) == adler_spec_a(bytes.as_ptr(), ((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)) - 1), old(to_integer((self.a as u32)))) by { rewrite(((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)) - 1), (((backing_length as u32) as i32) - at(tail_head, ((loop(5).iter.len() as u32) as i32)))); close(); }
       have truncating_remainder(to_integer(b), 65521) == adler_spec_b(bytes.as_ptr(), ((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)) - 1), old(to_integer((self.a as u32))), old(to_integer((self.b as u32)))) by { rewrite(((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)) - 1), (((backing_length as u32) as i32) - at(tail_head, ((loop(5).iter.len() as u32) as i32)))); close(); }
       apply(adler_prefix_a_step_one(bytes.as_ptr(), ((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)) - 1), old(to_integer((self.a as u32))), to_integer(a)));
       apply(adler_prefix_b_step_one(bytes.as_ptr(), ((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)) - 1), old(to_integer((self.a as u32))), old(to_integer((self.b as u32))), to_integer(a), to_integer(b)));
       have (byte as u32) <= 255u32;
       have to_integer(byte as u32) <= to_integer(255u32);
       have to_integer(byte as u32) <= 255 by deduce(to_integer(byte as u32) <= to_integer(255u32));
       apply(adler_tail_iterator_step(((remainder.len() as u32) as i32), at(tail_head, ((loop(5).iter.len() as u32) as i32)), to_integer(a), to_integer(b), to_integer(byte as u32)));
       have a <= 4294967295u32 - (byte as u32);
       let tail_add_a = loop(5).statement(0).entry;
       have to_integer(at(tail_add_a, a)) == to_integer(a) by close();
       have to_integer(at(tail_add_a, b)) == to_integer(b) by close();
       have to_integer(at(tail_add_a, byte as u32)) == to_integer((bytes[((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)) - 1)] as i32)) by deduce(to_integer(byte as u32) == to_integer((bytes[((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)) - 1)] as i32)));
       have truncating_remainder(to_integer(at(tail_add_a, a)) + to_integer(at(tail_add_a, byte as u32)), 65521) == adler_spec_a(bytes.as_ptr(), (((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)), old(to_integer((self.a as u32)))) by {
        rewrite((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)), ((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)) - 1) + 1);
        rewrite(to_integer(at(tail_add_a, a)), to_integer(a));
        rewrite(to_integer(at(tail_add_a, byte as u32)), to_integer((bytes[((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)) - 1)] as i32)));
        close();
       }
       have truncating_remainder(to_integer(at(tail_add_a, b)) + to_integer(at(tail_add_a, a)) + to_integer(at(tail_add_a, byte as u32)), 65521) == adler_spec_b(bytes.as_ptr(), (((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)), old(to_integer((self.a as u32))), old(to_integer((self.b as u32)))) by {
        rewrite((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)), ((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)) - 1) + 1);
        rewrite(to_integer(at(tail_add_a, b)), to_integer(b));
        rewrite(to_integer(at(tail_add_a, a)), to_integer(a));
        rewrite(to_integer(at(tail_add_a, byte as u32)), to_integer((bytes[((((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)) - 1)] as i32)));
        close();
       }

       have to_integer(at(tail_add_a, a)) + to_integer(at(tail_add_a, byte as u32)) <= 4294967295 by close();
       apply(integer::uint32_add_to_integer(at(tail_add_a, a), at(tail_add_a, byte as u32)));
       step_until(assignment(a, 2).entry); step();
       have a == at(tail_add_a, a) + at(tail_add_a, byte as u32) by close();
       have to_integer(a) == to_integer(at(tail_add_a, a)) + to_integer(at(tail_add_a, byte as u32)) by close();
       have to_integer(a) <= adler_tail_a_ceiling(adler_tail_consumed(((remainder.len() as u32) as i32), at(tail_head, ((loop(5).iter.len() as u32) as i32))) + 1) by close();
       have truncating_remainder(to_integer(a), 65521) == adler_spec_a(bytes.as_ptr(), (((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)), old(to_integer((self.a as u32)))) by { rewrite(to_integer(a), to_integer(at(tail_add_a, a)) + to_integer(at(tail_add_a, byte as u32))); close(); }
       have to_integer(b) == to_integer(at(tail_add_a, b)) by close();
       have to_integer(b) + to_integer(a) <= 4294967295 by close();
       have to_integer(b) + to_integer(a) <= adler_tail_b_ceiling(adler_tail_consumed(((remainder.len() as u32) as i32), at(tail_head, ((loop(5).iter.len() as u32) as i32))) + 1) by close();
       let tail_add_b = loop(5).statement(1).entry;
       have to_integer(at(tail_add_b, a)) == to_integer(at(tail_add_a, a)) + to_integer(at(tail_add_a, byte as u32)) by deduce(
        to_integer(a) == to_integer(at(tail_add_a, a)) + to_integer(at(tail_add_a, byte as u32))
       );
       have to_integer(at(tail_add_b, b)) == to_integer(at(tail_add_a, b)) by close();
       have to_integer(at(tail_add_b, b)) + to_integer(at(tail_add_b, a)) <= 4294967295 by close();
       apply(integer::uint32_add_to_integer(at(tail_add_b, b), at(tail_add_b, a)));
       have to_integer(a) <= 4294967295 by close();
       apply(integer::uint32_subtract_to_integer(4294967295u32, a));
       have to_integer(4294967295u32 - a) == 4294967295 - to_integer(a) by close();
       have to_integer(b) <= to_integer(4294967295u32 - a) by deduce(
        to_integer(b) + to_integer(a) <= 4294967295,
        to_integer(4294967295u32 - a) == 4294967295 - to_integer(a)
       );
       step_until(assignment(b, 6).entry); step();
       have b == at(tail_add_b, b) + at(tail_add_b, a) by close();
       have to_integer(b) == to_integer(at(tail_add_b, b)) + to_integer(at(tail_add_b, a)) by close();
       have to_integer(b) == to_integer(at(tail_add_a, b)) + to_integer(at(tail_add_a, a)) + to_integer(at(tail_add_a, byte as u32)) by deduce(
        to_integer(b) == to_integer(at(tail_add_b, b)) + to_integer(at(tail_add_b, a)),
        to_integer(at(tail_add_b, a)) == to_integer(at(tail_add_a, a)) + to_integer(at(tail_add_a, byte as u32)),
        to_integer(at(tail_add_b, b)) == to_integer(at(tail_add_a, b))
       );
       have to_integer(b) <= adler_tail_b_ceiling(adler_tail_consumed(((remainder.len() as u32) as i32), at(tail_head, ((loop(5).iter.len() as u32) as i32))) + 1) by close();
       have truncating_remainder(to_integer(b), 65521) == adler_spec_b(bytes.as_ptr(), (((backing_length as u32) as i32) - ((loop(5).iter.len() as u32) as i32)), old(to_integer((self.a as u32))), old(to_integer((self.b as u32)))) by { rewrite(to_integer(b), to_integer(at(tail_add_a, b)) + to_integer(at(tail_add_a, a)) + to_integer(at(tail_add_a, byte as u32))); close(); }
       step_until(loop.back_edge);
        have to_integer(loop(5).iter.len()) == to_integer(at(tail_head, loop(5).iter.len()) - 1u64);
        have to_integer(((loop(5).iter.len() as u32) as i32)) == to_integer(at(tail_head, ((loop(5).iter.len() as u32) as i32)) - 1) by { rewrite(to_integer(loop(5).iter.len()), to_integer(at(tail_head, loop(5).iter.len()) - 1u64)); close(); }
       apply(adler_tail_remaining_progress(((remainder.len() as u32) as i32), at(tail_head, ((loop(5).iter.len() as u32) as i32))));
       have adler_tail_consumed(((remainder.len() as u32) as i32), ((loop(5).iter.len() as u32) as i32)) == adler_tail_consumed(((remainder.len() as u32) as i32), at(tail_head, ((loop(5).iter.len() as u32) as i32))) + 1 by { rewrite(to_integer(((loop(5).iter.len() as u32) as i32)), to_integer(at(tail_head, ((loop(5).iter.len() as u32) as i32)) - 1)); close(); }
       have to_integer(a) <= adler_tail_a_ceiling(adler_tail_consumed(((remainder.len() as u32) as i32), ((loop(5).iter.len() as u32) as i32))) by { rewrite(adler_tail_consumed(((remainder.len() as u32) as i32), ((loop(5).iter.len() as u32) as i32)), adler_tail_consumed(((remainder.len() as u32) as i32), at(tail_head, ((loop(5).iter.len() as u32) as i32))) + 1); close(); }
       have to_integer(b) <= adler_tail_b_ceiling(adler_tail_consumed(((remainder.len() as u32) as i32), ((loop(5).iter.len() as u32) as i32))) by { rewrite(adler_tail_consumed(((remainder.len() as u32) as i32), ((loop(5).iter.len() as u32) as i32)), adler_tail_consumed(((remainder.len() as u32) as i32), at(tail_head, ((loop(5).iter.len() as u32) as i32))) + 1); close(); }
       have 0 <= to_integer(a); have to_integer(a) <= 4294967295; have 0 <= to_integer(b); have to_integer(b) <= 4294967295;
       have 0 <= ((loop(5).iter.len() as u32) as i32) and ((loop(5).iter.len() as u32) as i32) <= ((remainder.len() as u32) as i32) by {
        all {
         0 <= ((loop(5).iter.len() as u32) as i32) => {
          rewrite(to_integer(((loop(5).iter.len() as u32) as i32)), to_integer(at(tail_head, ((loop(5).iter.len() as u32) as i32)) - 1));
          close();
         }
         ((loop(5).iter.len() as u32) as i32) <= ((remainder.len() as u32) as i32) => {
          rewrite(to_integer(((loop(5).iter.len() as u32) as i32)), to_integer(at(tail_head, ((loop(5).iter.len() as u32) as i32)) - 1));
          close();
         }
        }
       }
       have to_integer(at(tail_head, loop(5).iter.len())) <= to_integer(remainder.len()) by close();
       have 1 <= to_integer(at(tail_head, loop(5).iter.len())) by close();
       apply(integer::uint64_subtract_to_integer(at(tail_head, loop(5).iter.len()), 1u64));
       have to_integer(loop(5).iter.len()) == to_integer(at(tail_head, loop(5).iter.len())) - 1 by close();
       have to_integer(loop(5).iter.len()) <= to_integer(remainder.len()) by deduce(
        to_integer(loop(5).iter.len()) == to_integer(at(tail_head, loop(5).iter.len())) - 1,
        to_integer(at(tail_head, loop(5).iter.len())) <= to_integer(remainder.len())
       );
       have loop(5).iter.len() <= remainder.len() by close();
       have at(tail_head, loop(5).iter.len()) <= backing_length by close();
       have loop(5).iter.len() <= backing_length by close();
       apply(integer::uint64_subtract_to_integer(backing_length, at(tail_head, loop(5).iter.len())));
       apply(integer::uint64_subtract_to_integer(backing_length, loop(5).iter.len()));
       have to_integer((backing_length - at(tail_head, loop(5).iter.len()))) + 1 <= 18446744073709551615 by deduce(
        to_integer((backing_length - at(tail_head, loop(5).iter.len()))) == to_integer(backing_length) - to_integer(at(tail_head, loop(5).iter.len())),
        to_integer(backing_length) <= 18446744073709551615,
        1 <= to_integer(at(tail_head, loop(5).iter.len()))
       );
       apply(integer::uint64_add_to_integer((backing_length - at(tail_head, loop(5).iter.len())), 1u64));
       have to_integer((backing_length - loop(5).iter.len())) == to_integer((backing_length - at(tail_head, loop(5).iter.len())) + 1u64) by deduce(
        to_integer((backing_length - loop(5).iter.len())) == to_integer(backing_length) - to_integer(loop(5).iter.len()),
        to_integer((backing_length - at(tail_head, loop(5).iter.len())) + 1u64) == to_integer((backing_length - at(tail_head, loop(5).iter.len()))) + 1,
        to_integer((backing_length - at(tail_head, loop(5).iter.len()))) == to_integer(backing_length) - to_integer(at(tail_head, loop(5).iter.len())),
        to_integer(loop(5).iter.len()) == to_integer(at(tail_head, loop(5).iter.len())) - 1
       );
       have loop(5).iter.len() < at(tail_head, loop(5).iter.len()) by deduce(to_integer(loop(5).iter.len()) == to_integer(at(tail_head, loop(5).iter.len())) - 1);
       have loop(5).iter.as_slice().as_ptr() == byte_offset(at(tail_head, loop(5).iter.as_slice().as_ptr()), 1) by close();
       apply(adler_uint64_pointer_association(bytes.as_ptr(), (backing_length - at(tail_head, loop(5).iter.len())), 1u64));
       have loop(5).iter.as_slice().as_ptr() == bytes.as_ptr() + (backing_length - loop(5).iter.len()) by {
        rewrite(loop(5).iter.as_slice().as_ptr(), byte_offset(at(tail_head, loop(5).iter.as_slice().as_ptr()), 1));
        rewrite(at(tail_head, loop(5).iter.as_slice().as_ptr()), bytes.as_ptr() + (backing_length - at(tail_head, loop(5).iter.len())));
        rewrite(to_integer((backing_length - loop(5).iter.len())), to_integer((backing_length - at(tail_head, loop(5).iter.len())) + 1u64));
        close();
       }
       have defined((((backing_length as u32) as i32)) - (((loop(5).iter.len() as u32) as i32))) by close();
      }
     }

     step_until(statement(22).entry);
     have at(loop(5).exit, loop(5).iter.len()) == 0u64 by deduce(not (0u64 < at(loop(5).exit, loop(5).iter.len())));
     have at(loop(5).exit, ((loop(5).iter.len() as u32) as i32)) == 0 by { rewrite(at(loop(5).exit, loop(5).iter.len()), 0u64); close(); }
     have truncating_remainder(to_integer(at(loop(5).exit, a)), 65521) == adler_spec_a(bytes.as_ptr(), (((backing_length as u32) as i32) - at(loop(5).exit, ((loop(5).iter.len() as u32) as i32))), old(to_integer((self.a as u32)))) by close();
     have to_integer(a) == to_integer(at(loop(5).exit, a)) by close();
     have to_integer(((backing_length as u32) as i32)) == to_integer((((backing_length as u32) as i32) - at(loop(5).exit, ((loop(5).iter.len() as u32) as i32)))) by { rewrite(at(loop(5).exit, ((loop(5).iter.len() as u32) as i32)), 0); close(); }
     have truncating_remainder(to_integer(a), 65521) == adler_spec_a(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32)))) by { rewrite(to_integer(a), to_integer(at(loop(5).exit, a))); rewrite(to_integer(((backing_length as u32) as i32)), to_integer((((backing_length as u32) as i32) - at(loop(5).exit, ((loop(5).iter.len() as u32) as i32))))); close(); }
     have truncating_remainder(to_integer(at(loop(5).exit, b)), 65521) == adler_spec_b(bytes.as_ptr(), (((backing_length as u32) as i32) - at(loop(5).exit, ((loop(5).iter.len() as u32) as i32))), old(to_integer((self.a as u32))), old(to_integer((self.b as u32)))) by close();
     have to_integer(b) == to_integer(at(loop(5).exit, b)) by close();
     have to_integer(((backing_length as u32) as i32)) == to_integer((((backing_length as u32) as i32) - at(loop(5).exit, ((loop(5).iter.len() as u32) as i32)))) by { rewrite(at(loop(5).exit, ((loop(5).iter.len() as u32) as i32)), 0); close(); }
     have truncating_remainder(to_integer(b), 65521) == adler_spec_b(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32))), old(to_integer((self.b as u32)))) by { rewrite(to_integer(b), to_integer(at(loop(5).exit, b))); rewrite(to_integer(((backing_length as u32) as i32)), to_integer((((backing_length as u32) as i32) - at(loop(5).exit, ((loop(5).iter.len() as u32) as i32))))); close(); }
     have forall (k: int32) { 0 <= k and k < ((backing_length as u32) as i32) implies bytes[k] == old(bytes[k]) } by close();
     apply(adler_index_observation(backing_length));
     apply(adler_spec_extensional(bytes.as_ptr(), old(bytes.as_ptr()), ((backing_length as u32) as i32), old(to_integer((self.a as u32))), old(to_integer((self.b as u32)))));
     have adler_spec_a(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32)))) == old(adler_spec_a(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32))))) by deduce(adler_spec_a(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32)))) == adler_spec_a(old(bytes.as_ptr()), ((backing_length as u32) as i32), old(to_integer((self.a as u32)))));
     have adler_spec_b(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32))), old(to_integer((self.b as u32)))) == old(adler_spec_b(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32))), old(to_integer((self.b as u32))))) by deduce(adler_spec_b(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32))), old(to_integer((self.b as u32)))) == adler_spec_b(old(bytes.as_ptr()), ((backing_length as u32) as i32), old(to_integer((self.a as u32))), old(to_integer((self.b as u32)))));
     have truncating_remainder(to_integer(a), 65521) == old(adler_spec_a(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32))))) by {
      rewrite(truncating_remainder(to_integer(a), 65521), adler_spec_a(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32)))));
      close();
     }
     have truncating_remainder(to_integer(b), 65521) == old(adler_spec_b(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32))), old(to_integer((self.b as u32))))) by {
      rewrite(truncating_remainder(to_integer(b), 65521), adler_spec_b(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32))), old(to_integer((self.b as u32)))));
      close();
     }
     let tail_done = statement(22).entry;
     have truncating_remainder(to_integer(at(tail_done, a)), 65521) == old(adler_spec_a(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32))))) by deduce(truncating_remainder(to_integer(a), 65521) == old(adler_spec_a(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32))))));
     have truncating_remainder(to_integer(at(tail_done, b)), 65521) == old(adler_spec_b(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32))), old(to_integer((self.b as u32))))) by deduce(truncating_remainder(to_integer(b), 65521) == old(adler_spec_b(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32))), old(to_integer((self.b as u32))))));

     apply(integer::uint32_remainder_to_integer(at(tail_done, a), 65521u32));
     have to_integer((at(tail_done, a) % 65521u32)) == truncating_remainder(to_integer(at(tail_done, a)), 65521) by close();
     have to_integer((at(tail_done, a) % 65521u32)) == old(adler_spec_a(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32))))) by { rewrite(to_integer((at(tail_done, a) % 65521u32)), truncating_remainder(to_integer(at(tail_done, a)), 65521)); close(); }
     have (at(tail_done, a) % 65521u32) < 65521u32;
     have 0 <= to_integer((at(tail_done, a) % 65521u32));
     have to_integer((at(tail_done, a) % 65521u32)) <= 4294967295;
     have to_integer((at(tail_done, a) % 65521u32)) < 65521 by deduce(to_integer((at(tail_done, a) % 65521u32)) < to_integer(65521u32));

     apply(integer::uint32_remainder_to_integer(at(tail_done, b), 65521u32));
     have to_integer((at(tail_done, b) % 65521u32)) == truncating_remainder(to_integer(at(tail_done, b)), 65521) by close();
     have to_integer((at(tail_done, b) % 65521u32)) == old(adler_spec_b(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32))), old(to_integer((self.b as u32))))) by { rewrite(to_integer((at(tail_done, b) % 65521u32)), truncating_remainder(to_integer(at(tail_done, b)), 65521)); close(); }
     have (at(tail_done, b) % 65521u32) < 65521u32;
     have 0 <= to_integer((at(tail_done, b) % 65521u32));
     have to_integer((at(tail_done, b) % 65521u32)) <= 4294967295;
     have to_integer((at(tail_done, b) % 65521u32)) < 65521 by deduce(to_integer((at(tail_done, b) % 65521u32)) < to_integer(65521u32));

     step_until(function.exit);
     have statement(22).call(0).result == 65521u32 by close();
     have self.a == ((at(tail_done, a) % statement(22).call(0).result) as u16) by close();
     have self.a == ((at(tail_done, a) % 65521u32) as u16) by { rewrite(self.a, ((at(tail_done, a) % statement(22).call(0).result) as u16)); rewrite(statement(22).call(0).result, 65521u32); close(); }
     apply(adler_narrow_residue((at(tail_done, a) % 65521u32)));
     have to_integer(self.a) == to_integer((at(tail_done, a) % 65521u32)) by {
      rewrite(self.a, ((at(tail_done, a) % 65521u32) as u16));
      close();
     }
     have to_integer(self.a) == old(adler_spec_a(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32))))) by { rewrite(to_integer(self.a), to_integer((at(tail_done, a) % 65521u32))); close(); }
     have to_integer((at(tail_done, a) % 65521u32)) < 65521;
     have to_integer(self.a) < 65521 by { rewrite(to_integer(self.a), to_integer((at(tail_done, a) % 65521u32))); close(); }
     have statement(23).call(0).result == 65521u32 by close();
     have self.b == ((at(tail_done, b) % statement(23).call(0).result) as u16) by close();
     have self.b == ((at(tail_done, b) % 65521u32) as u16) by { rewrite(self.b, ((at(tail_done, b) % statement(23).call(0).result) as u16)); rewrite(statement(23).call(0).result, 65521u32); close(); }
     apply(adler_narrow_residue((at(tail_done, b) % 65521u32)));
     have to_integer(self.b) == to_integer((at(tail_done, b) % 65521u32)) by {
      rewrite(self.b, ((at(tail_done, b) % 65521u32) as u16));
      close();
     }
     have to_integer(self.b) == old(adler_spec_b(bytes.as_ptr(), ((backing_length as u32) as i32), old(to_integer((self.a as u32))), old(to_integer((self.b as u32))))) by { rewrite(to_integer(self.b), to_integer((at(tail_done, b) % 65521u32))); close(); }
     have to_integer((at(tail_done, b) % 65521u32)) < 65521;
     have to_integer(self.b) < 65521 by { rewrite(to_integer(self.b), to_integer((at(tail_done, b) % 65521u32))); close(); }
     apply(adler_uint16_below_mod(self.a));
     apply(adler_uint16_below_mod(self.b));
     have old(((bytes.len() as u32) as i32)) == ((backing_length as u32) as i32) by close();
     have to_integer(self.a) == old(adler_spec_a(bytes.as_ptr(), ((bytes.len() as u32) as i32), old(to_integer((self.a as u32))))) by {
      rewrite(old(((bytes.len() as u32) as i32)), ((backing_length as u32) as i32));
      close();
     }
     have to_integer(self.b) == old(adler_spec_b(bytes.as_ptr(), ((bytes.len() as u32) as i32), old(to_integer((self.a as u32))), old(to_integer((self.b as u32))))) by {
      rewrite(old(((bytes.len() as u32) as i32)), ((backing_length as u32) as i32));
      close();
     }
     // Return both owned fields before discharging the checksum claims.
     deduce();
     deduce();
     deduce(self.a < 65521);
     deduce(self.b < 65521);
     deduce(to_integer(self.a) == old(adler_spec_a(bytes.as_ptr(), ((bytes.len() as u32) as i32), old(to_integer((self.a as u32))))));
     deduce(to_integer(self.b) == old(adler_spec_b(bytes.as_ptr(), ((bytes.len() as u32) as i32), old(to_integer((self.a as u32))), old(to_integer((self.b as u32))))));
    }
}


impl adler2::Adler32 {
    fn compute::MOD() -> u32 { ensures result == 65521u32; }
}
impl adler2::Adler32 {
    fn compute::CHUNK_SIZE() -> usize { ensures result == 22208u64; }
}

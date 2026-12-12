import click::integer;

target "x86_64-unknown-linux-gnu";
verifying "../../vendor/zlib-1.3.1/adler32.c";
import "block.click";
uint64 adler32_z(uint64 adler, const uint8* buf, uint64 len) {
 requires adler == 1u64;
 requires len == 16u64;
 requires buf != 0;
 views buf[0u64..len];
 ensures to_integer(result) == adler_spec_checksum_u64(old(buf), 16u64, 1, 0);
 ensures forall (k: uint64) { k < 16u64 implies old(buf)[k] == old(buf[k]) };
} by {
 have viewable(buf[0u64..len]) by close();
 step_until(statement(1).entry);
 have separate(statement(0).footprint, memory(buf[0u64..len])) by close();
 have viewable(buf[0u64..len]) by {
  preserve(memory(buf[0u64..len]), statement(0));
 }
 step_until(statement(2).entry);
 have separate(statement(1).footprint, memory(buf[0u64..len])) by close();
 have viewable(buf[0u64..len]) by {
  preserve(memory(buf[0u64..len]), statement(1));
 }
 step_until(statement(3).entry);
 have separate(statement(2).footprint, memory(buf[0u64..len])) by close();
 have viewable(buf[0u64..len]) by {
  preserve(memory(buf[0u64..len]), statement(2));
 }
 step_until(loop(3).entry);
 have viewable(buf[0u64..len]) by close();
 loop {
  decreases to_integer(len);
  views buf[0u64..len];
  invariant len == 0u64 or len == 16u64;
  invariant len <= 16u64;
  invariant buf == old(buf) + (16u64 - len);
  invariant viewable(buf[0u64..len]);
  invariant to_integer(adler) == 1 + adler_byte_sum(old(buf), zlib_prefix_count(16u64, len));
  invariant to_integer(sum2) == to_integer(zlib_prefix_count(16u64, len)) + adler_weighted_sum(old(buf), zlib_prefix_count(16u64, len), zlib_prefix_count(16u64, len));
  invariant to_integer(adler) <= 1 + 255 * to_integer(zlib_prefix_count(16u64, len));
  invariant to_integer(sum2) <= 1415761 * to_integer(zlib_prefix_count(16u64, len));
  initialize by {
   have len <= 16u64 by close();
   have adler == 1u64 by close();
   have sum2 == 0u64 by close();
   have to_integer(adler) == 1 by deduce(adler == 1u64);
   have to_integer(sum2) == 0 by deduce(sum2 == 0u64);
   have zlib_prefix_count(16u64, len) == 0 by { reveal(zlib_prefix_count(16u64, len)); close(); }
   apply(adler_sum_empty(old(buf), 0));
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 0) by deduce(to_integer(adler) == 1, adler_byte_sum(old(buf), 0) == 0);
   have to_integer(sum2) == to_integer(0) + adler_weighted_sum(old(buf), 0, 0) by {
    rewrite(adler_weighted_sum(old(buf), 0, 0), 0);
    deduce(to_integer(sum2) == 0);
   }
   have to_integer(adler) <= 1 + 255 * to_integer(0) by deduce(to_integer(adler) == 1);
   have to_integer(sum2) <= 1415761 * to_integer(0) by deduce(to_integer(sum2) == 0);
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), zlib_prefix_count(16u64, len)) by { rewrite(zlib_prefix_count(16u64, len), 0); close(); }
   have to_integer(sum2) == to_integer(zlib_prefix_count(16u64, len)) + adler_weighted_sum(old(buf), zlib_prefix_count(16u64, len), zlib_prefix_count(16u64, len)) by { rewrite(zlib_prefix_count(16u64, len), 0); close(); }
   have to_integer(adler) <= 1 + 255 * to_integer(zlib_prefix_count(16u64, len)) by { rewrite(zlib_prefix_count(16u64, len), 0); close(); }
   have to_integer(sum2) <= 1415761 * to_integer(zlib_prefix_count(16u64, len)) by { rewrite(zlib_prefix_count(16u64, len), 0); close(); }
   close();
  }
  maintain by {
   have len == 16u64 by {
    cases {
     len == 0u64 => {
      have not (len >= 16u64) by { rewrite(len, 0u64); close(); }
      close();
     }
     len == 16u64 => { close(); }
    }
   }
   have zlib_prefix_count(16u64, len) == 0 by { reveal(zlib_prefix_count(16u64, len)); close(); }
   have buf == old(buf) by close();
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 0) by { rewrite(0, zlib_prefix_count(16u64, len)); close(); }
   have to_integer(zlib_prefix_count(16u64, len)) == 0 by deduce(zlib_prefix_count(16u64, len) == 0);
   have adler_weighted_sum(old(buf), zlib_prefix_count(16u64, len), zlib_prefix_count(16u64, len)) == adler_weighted_sum(old(buf), 0, 0) by { rewrite(zlib_prefix_count(16u64, len), 0); close(); }
   have to_integer(sum2) == to_integer(0) + adler_weighted_sum(old(buf), 0, 0) by {
    rewrite(to_integer(sum2), to_integer(zlib_prefix_count(16u64, len)) + adler_weighted_sum(old(buf), zlib_prefix_count(16u64, len), zlib_prefix_count(16u64, len)));
    rewrite(adler_weighted_sum(old(buf), zlib_prefix_count(16u64, len), zlib_prefix_count(16u64, len)), adler_weighted_sum(old(buf), 0, 0));
    rewrite(to_integer(zlib_prefix_count(16u64, len)), 0);
    close();
   }
   have to_integer(adler) <= 1 + 255 * to_integer(0) by deduce(
    to_integer(adler) <= 1 + 255 * to_integer(zlib_prefix_count(16u64, len)),
    to_integer(zlib_prefix_count(16u64, len)) == 0
   );
   have to_integer(sum2) <= 1415761 * to_integer(0) by deduce(
    to_integer(sum2) <= 1415761 * to_integer(zlib_prefix_count(16u64, len)),
    to_integer(zlib_prefix_count(16u64, len)) == 0
   );
   have viewable(buf[0u64..16u64]) by close();
   have to_integer(len) == 16 by deduce(len == 16u64);
   let before_block = loop(3).head;
   step();
   have len == 0u64 by close();
   step_until(assignment(adler, 22).entry);
   have buf[0] == old(buf)[0] by deduce(buf == old(buf));
   apply(zlib_native_component_step(old(buf), 0, adler, sum2, buf[0]));
   let byte_0 = region(106).entry;
   step();
   step_until(assignment(sum2, 22).entry);
   step();
   have adler == at(byte_0, adler + buf[0] as uint32 as uint64) by close();
   have sum2 == at(byte_0, sum2 + (adler + buf[0] as uint32 as uint64)) by close();
   have to_integer(adler) == at(byte_0, to_integer(adler + buf[0] as uint32 as uint64)) by {
    rewrite(adler, at(byte_0, adler + buf[0] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 1) by {
    rewrite(to_integer(adler), at(byte_0, to_integer(adler + buf[0] as uint32 as uint64)));
    deduce(at(byte_0, to_integer(adler + buf[0] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), 1));
   }
   have to_integer(sum2) == at(byte_0, to_integer(sum2 + (adler + buf[0] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_0, sum2 + (adler + buf[0] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer(1) + adler_weighted_sum(old(buf), 1, 1) by {
    rewrite(to_integer(sum2), at(byte_0, to_integer(sum2 + (adler + buf[0] as uint32 as uint64))));
    deduce(at(byte_0, to_integer(sum2 + (adler + buf[0] as uint32 as uint64))) == to_integer(1) + adler_weighted_sum(old(buf), 1, 1));
   }
   have to_integer(adler) <= 1 + 255 * to_integer(1) by deduce(
    adler == at(byte_0, adler + buf[0] as uint32 as uint64),
    at(byte_0, to_integer(adler + buf[0] as uint32 as uint64)) <= 1 + 255 * to_integer(1)
   );
   have to_integer(sum2) <= 1415761 * to_integer(1) by deduce(
    sum2 == at(byte_0, sum2 + (adler + buf[0] as uint32 as uint64)),
    at(byte_0, to_integer(sum2 + (adler + buf[0] as uint32 as uint64))) <= 1415761 * to_integer(1)
   );
   step_until(assignment(adler, 23).entry);
   have buf + 1 == old(buf) + 1 by {
    rewrite(buf, old(buf));
    close();
   }
   have buf[1] == old(buf)[1] by deduce(buf + 1 == old(buf) + 1);
   apply(zlib_native_component_step(old(buf), 1, adler, sum2, buf[1]));
   let byte_1 = region(109).entry;
   step();
   step_until(assignment(sum2, 23).entry);
   step();
   have adler == at(byte_1, adler + buf[1] as uint32 as uint64) by close();
   have sum2 == at(byte_1, sum2 + (adler + buf[1] as uint32 as uint64)) by close();
   have to_integer(adler) == at(byte_1, to_integer(adler + buf[1] as uint32 as uint64)) by {
    rewrite(adler, at(byte_1, adler + buf[1] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 2) by {
    rewrite(to_integer(adler), at(byte_1, to_integer(adler + buf[1] as uint32 as uint64)));
    deduce(at(byte_1, to_integer(adler + buf[1] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), 2));
   }
   have to_integer(sum2) == at(byte_1, to_integer(sum2 + (adler + buf[1] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_1, sum2 + (adler + buf[1] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer(2) + adler_weighted_sum(old(buf), 2, 2) by {
    rewrite(to_integer(sum2), at(byte_1, to_integer(sum2 + (adler + buf[1] as uint32 as uint64))));
    deduce(at(byte_1, to_integer(sum2 + (adler + buf[1] as uint32 as uint64))) == to_integer(2) + adler_weighted_sum(old(buf), 2, 2));
   }
   have to_integer(adler) <= 1 + 255 * to_integer(2) by deduce(
    adler == at(byte_1, adler + buf[1] as uint32 as uint64),
    at(byte_1, to_integer(adler + buf[1] as uint32 as uint64)) <= 1 + 255 * to_integer(2)
   );
   have to_integer(sum2) <= 1415761 * to_integer(2) by deduce(
    sum2 == at(byte_1, sum2 + (adler + buf[1] as uint32 as uint64)),
    at(byte_1, to_integer(sum2 + (adler + buf[1] as uint32 as uint64))) <= 1415761 * to_integer(2)
   );
   step_until(assignment(adler, 24).entry);
   have buf + 2 == old(buf) + 2 by {
    rewrite(buf, old(buf));
    close();
   }
   have buf[2] == old(buf)[2] by deduce(buf + 2 == old(buf) + 2);
   apply(zlib_native_component_step(old(buf), 2, adler, sum2, buf[2]));
   let byte_2 = region(113).entry;
   step();
   step_until(assignment(sum2, 24).entry);
   step();
   have adler == at(byte_2, adler + buf[2] as uint32 as uint64) by close();
   have sum2 == at(byte_2, sum2 + (adler + buf[2] as uint32 as uint64)) by close();
   have to_integer(adler) == at(byte_2, to_integer(adler + buf[2] as uint32 as uint64)) by {
    rewrite(adler, at(byte_2, adler + buf[2] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 3) by {
    rewrite(to_integer(adler), at(byte_2, to_integer(adler + buf[2] as uint32 as uint64)));
    deduce(at(byte_2, to_integer(adler + buf[2] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), 3));
   }
   have to_integer(sum2) == at(byte_2, to_integer(sum2 + (adler + buf[2] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_2, sum2 + (adler + buf[2] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer(3) + adler_weighted_sum(old(buf), 3, 3) by {
    rewrite(to_integer(sum2), at(byte_2, to_integer(sum2 + (adler + buf[2] as uint32 as uint64))));
    deduce(at(byte_2, to_integer(sum2 + (adler + buf[2] as uint32 as uint64))) == to_integer(3) + adler_weighted_sum(old(buf), 3, 3));
   }
   have to_integer(adler) <= 1 + 255 * to_integer(3) by deduce(
    adler == at(byte_2, adler + buf[2] as uint32 as uint64),
    at(byte_2, to_integer(adler + buf[2] as uint32 as uint64)) <= 1 + 255 * to_integer(3)
   );
   have to_integer(sum2) <= 1415761 * to_integer(3) by deduce(
    sum2 == at(byte_2, sum2 + (adler + buf[2] as uint32 as uint64)),
    at(byte_2, to_integer(sum2 + (adler + buf[2] as uint32 as uint64))) <= 1415761 * to_integer(3)
   );
   step_until(assignment(adler, 25).entry);
   have buf + 3 == old(buf) + 3 by {
    rewrite(buf, old(buf));
    close();
   }
   have buf[3] == old(buf)[3] by deduce(buf + 3 == old(buf) + 3);
   apply(zlib_native_component_step(old(buf), 3, adler, sum2, buf[3]));
   let byte_3 = region(116).entry;
   step();
   step_until(assignment(sum2, 25).entry);
   step();
   have adler == at(byte_3, adler + buf[3] as uint32 as uint64) by close();
   have sum2 == at(byte_3, sum2 + (adler + buf[3] as uint32 as uint64)) by close();
   have to_integer(adler) == at(byte_3, to_integer(adler + buf[3] as uint32 as uint64)) by {
    rewrite(adler, at(byte_3, adler + buf[3] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 4) by {
    rewrite(to_integer(adler), at(byte_3, to_integer(adler + buf[3] as uint32 as uint64)));
    deduce(at(byte_3, to_integer(adler + buf[3] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), 4));
   }
   have to_integer(sum2) == at(byte_3, to_integer(sum2 + (adler + buf[3] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_3, sum2 + (adler + buf[3] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer(4) + adler_weighted_sum(old(buf), 4, 4) by {
    rewrite(to_integer(sum2), at(byte_3, to_integer(sum2 + (adler + buf[3] as uint32 as uint64))));
    deduce(at(byte_3, to_integer(sum2 + (adler + buf[3] as uint32 as uint64))) == to_integer(4) + adler_weighted_sum(old(buf), 4, 4));
   }
   have to_integer(adler) <= 1 + 255 * to_integer(4) by deduce(
    adler == at(byte_3, adler + buf[3] as uint32 as uint64),
    at(byte_3, to_integer(adler + buf[3] as uint32 as uint64)) <= 1 + 255 * to_integer(4)
   );
   have to_integer(sum2) <= 1415761 * to_integer(4) by deduce(
    sum2 == at(byte_3, sum2 + (adler + buf[3] as uint32 as uint64)),
    at(byte_3, to_integer(sum2 + (adler + buf[3] as uint32 as uint64))) <= 1415761 * to_integer(4)
   );
   step_until(assignment(adler, 26).entry);
   have buf + 4 == old(buf) + 4 by {
    rewrite(buf, old(buf));
    close();
   }
   have buf[4] == old(buf)[4] by deduce(buf + 4 == old(buf) + 4);
   apply(zlib_native_component_step(old(buf), 4, adler, sum2, buf[4]));
   let byte_4 = region(121).entry;
   step();
   step_until(assignment(sum2, 26).entry);
   step();
   have adler == at(byte_4, adler + buf[4] as uint32 as uint64) by close();
   have sum2 == at(byte_4, sum2 + (adler + buf[4] as uint32 as uint64)) by close();
   have to_integer(adler) == at(byte_4, to_integer(adler + buf[4] as uint32 as uint64)) by {
    rewrite(adler, at(byte_4, adler + buf[4] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 5) by {
    rewrite(to_integer(adler), at(byte_4, to_integer(adler + buf[4] as uint32 as uint64)));
    deduce(at(byte_4, to_integer(adler + buf[4] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), 5));
   }
   have to_integer(sum2) == at(byte_4, to_integer(sum2 + (adler + buf[4] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_4, sum2 + (adler + buf[4] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer(5) + adler_weighted_sum(old(buf), 5, 5) by {
    rewrite(to_integer(sum2), at(byte_4, to_integer(sum2 + (adler + buf[4] as uint32 as uint64))));
    deduce(at(byte_4, to_integer(sum2 + (adler + buf[4] as uint32 as uint64))) == to_integer(5) + adler_weighted_sum(old(buf), 5, 5));
   }
   have to_integer(adler) <= 1 + 255 * to_integer(5) by deduce(
    adler == at(byte_4, adler + buf[4] as uint32 as uint64),
    at(byte_4, to_integer(adler + buf[4] as uint32 as uint64)) <= 1 + 255 * to_integer(5)
   );
   have to_integer(sum2) <= 1415761 * to_integer(5) by deduce(
    sum2 == at(byte_4, sum2 + (adler + buf[4] as uint32 as uint64)),
    at(byte_4, to_integer(sum2 + (adler + buf[4] as uint32 as uint64))) <= 1415761 * to_integer(5)
   );
   step_until(assignment(adler, 27).entry);
   have buf + 5 == old(buf) + 5 by {
    rewrite(buf, old(buf));
    close();
   }
   have buf[5] == old(buf)[5] by deduce(buf + 5 == old(buf) + 5);
   apply(zlib_native_component_step(old(buf), 5, adler, sum2, buf[5]));
   let byte_5 = region(124).entry;
   step();
   step_until(assignment(sum2, 27).entry);
   step();
   have adler == at(byte_5, adler + buf[5] as uint32 as uint64) by close();
   have sum2 == at(byte_5, sum2 + (adler + buf[5] as uint32 as uint64)) by close();
   have to_integer(adler) == at(byte_5, to_integer(adler + buf[5] as uint32 as uint64)) by {
    rewrite(adler, at(byte_5, adler + buf[5] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 6) by {
    rewrite(to_integer(adler), at(byte_5, to_integer(adler + buf[5] as uint32 as uint64)));
    deduce(at(byte_5, to_integer(adler + buf[5] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), 6));
   }
   have to_integer(sum2) == at(byte_5, to_integer(sum2 + (adler + buf[5] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_5, sum2 + (adler + buf[5] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer(6) + adler_weighted_sum(old(buf), 6, 6) by {
    rewrite(to_integer(sum2), at(byte_5, to_integer(sum2 + (adler + buf[5] as uint32 as uint64))));
    deduce(at(byte_5, to_integer(sum2 + (adler + buf[5] as uint32 as uint64))) == to_integer(6) + adler_weighted_sum(old(buf), 6, 6));
   }
   have to_integer(adler) <= 1 + 255 * to_integer(6) by deduce(
    adler == at(byte_5, adler + buf[5] as uint32 as uint64),
    at(byte_5, to_integer(adler + buf[5] as uint32 as uint64)) <= 1 + 255 * to_integer(6)
   );
   have to_integer(sum2) <= 1415761 * to_integer(6) by deduce(
    sum2 == at(byte_5, sum2 + (adler + buf[5] as uint32 as uint64)),
    at(byte_5, to_integer(sum2 + (adler + buf[5] as uint32 as uint64))) <= 1415761 * to_integer(6)
   );
   step_until(assignment(adler, 28).entry);
   have buf + 6 == old(buf) + 6 by {
    rewrite(buf, old(buf));
    close();
   }
   have buf[6] == old(buf)[6] by deduce(buf + 6 == old(buf) + 6);
   apply(zlib_native_component_step(old(buf), 6, adler, sum2, buf[6]));
   let byte_6 = region(128).entry;
   step();
   step_until(assignment(sum2, 28).entry);
   step();
   have adler == at(byte_6, adler + buf[6] as uint32 as uint64) by close();
   have sum2 == at(byte_6, sum2 + (adler + buf[6] as uint32 as uint64)) by close();
   have to_integer(adler) == at(byte_6, to_integer(adler + buf[6] as uint32 as uint64)) by {
    rewrite(adler, at(byte_6, adler + buf[6] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 7) by {
    rewrite(to_integer(adler), at(byte_6, to_integer(adler + buf[6] as uint32 as uint64)));
    deduce(at(byte_6, to_integer(adler + buf[6] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), 7));
   }
   have to_integer(sum2) == at(byte_6, to_integer(sum2 + (adler + buf[6] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_6, sum2 + (adler + buf[6] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer(7) + adler_weighted_sum(old(buf), 7, 7) by {
    rewrite(to_integer(sum2), at(byte_6, to_integer(sum2 + (adler + buf[6] as uint32 as uint64))));
    deduce(at(byte_6, to_integer(sum2 + (adler + buf[6] as uint32 as uint64))) == to_integer(7) + adler_weighted_sum(old(buf), 7, 7));
   }
   have to_integer(adler) <= 1 + 255 * to_integer(7) by deduce(
    adler == at(byte_6, adler + buf[6] as uint32 as uint64),
    at(byte_6, to_integer(adler + buf[6] as uint32 as uint64)) <= 1 + 255 * to_integer(7)
   );
   have to_integer(sum2) <= 1415761 * to_integer(7) by deduce(
    sum2 == at(byte_6, sum2 + (adler + buf[6] as uint32 as uint64)),
    at(byte_6, to_integer(sum2 + (adler + buf[6] as uint32 as uint64))) <= 1415761 * to_integer(7)
   );
   step_until(assignment(adler, 29).entry);
   have buf + 7 == old(buf) + 7 by {
    rewrite(buf, old(buf));
    close();
   }
   have buf[7] == old(buf)[7] by deduce(buf + 7 == old(buf) + 7);
   apply(zlib_native_component_step(old(buf), 7, adler, sum2, buf[7]));
   let byte_7 = region(131).entry;
   step();
   step_until(assignment(sum2, 29).entry);
   step();
   have adler == at(byte_7, adler + buf[7] as uint32 as uint64) by close();
   have sum2 == at(byte_7, sum2 + (adler + buf[7] as uint32 as uint64)) by close();
   have to_integer(adler) == at(byte_7, to_integer(adler + buf[7] as uint32 as uint64)) by {
    rewrite(adler, at(byte_7, adler + buf[7] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 8) by {
    rewrite(to_integer(adler), at(byte_7, to_integer(adler + buf[7] as uint32 as uint64)));
    deduce(at(byte_7, to_integer(adler + buf[7] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), 8));
   }
   have to_integer(sum2) == at(byte_7, to_integer(sum2 + (adler + buf[7] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_7, sum2 + (adler + buf[7] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer(8) + adler_weighted_sum(old(buf), 8, 8) by {
    rewrite(to_integer(sum2), at(byte_7, to_integer(sum2 + (adler + buf[7] as uint32 as uint64))));
    deduce(at(byte_7, to_integer(sum2 + (adler + buf[7] as uint32 as uint64))) == to_integer(8) + adler_weighted_sum(old(buf), 8, 8));
   }
   have to_integer(adler) <= 1 + 255 * to_integer(8) by deduce(
    adler == at(byte_7, adler + buf[7] as uint32 as uint64),
    at(byte_7, to_integer(adler + buf[7] as uint32 as uint64)) <= 1 + 255 * to_integer(8)
   );
   have to_integer(sum2) <= 1415761 * to_integer(8) by deduce(
    sum2 == at(byte_7, sum2 + (adler + buf[7] as uint32 as uint64)),
    at(byte_7, to_integer(sum2 + (adler + buf[7] as uint32 as uint64))) <= 1415761 * to_integer(8)
   );
   step_until(assignment(adler, 30).entry);
   have buf + 8 == old(buf) + 8 by {
    rewrite(buf, old(buf));
    close();
   }
   have buf[8] == old(buf)[8] by deduce(buf + 8 == old(buf) + 8);
   apply(zlib_native_component_step(old(buf), 8, adler, sum2, buf[8]));
   let byte_8 = region(137).entry;
   step();
   step_until(assignment(sum2, 30).entry);
   step();
   have adler == at(byte_8, adler + buf[8] as uint32 as uint64) by close();
   have sum2 == at(byte_8, sum2 + (adler + buf[8] as uint32 as uint64)) by close();
   have to_integer(adler) == at(byte_8, to_integer(adler + buf[8] as uint32 as uint64)) by {
    rewrite(adler, at(byte_8, adler + buf[8] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 9) by {
    rewrite(to_integer(adler), at(byte_8, to_integer(adler + buf[8] as uint32 as uint64)));
    deduce(at(byte_8, to_integer(adler + buf[8] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), 9));
   }
   have to_integer(sum2) == at(byte_8, to_integer(sum2 + (adler + buf[8] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_8, sum2 + (adler + buf[8] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer(9) + adler_weighted_sum(old(buf), 9, 9) by {
    rewrite(to_integer(sum2), at(byte_8, to_integer(sum2 + (adler + buf[8] as uint32 as uint64))));
    deduce(at(byte_8, to_integer(sum2 + (adler + buf[8] as uint32 as uint64))) == to_integer(9) + adler_weighted_sum(old(buf), 9, 9));
   }
   have to_integer(adler) <= 1 + 255 * to_integer(9) by deduce(
    adler == at(byte_8, adler + buf[8] as uint32 as uint64),
    at(byte_8, to_integer(adler + buf[8] as uint32 as uint64)) <= 1 + 255 * to_integer(9)
   );
   have to_integer(sum2) <= 1415761 * to_integer(9) by deduce(
    sum2 == at(byte_8, sum2 + (adler + buf[8] as uint32 as uint64)),
    at(byte_8, to_integer(sum2 + (adler + buf[8] as uint32 as uint64))) <= 1415761 * to_integer(9)
   );
   step_until(assignment(adler, 31).entry);
   have buf + 9 == old(buf) + 9 by {
    rewrite(buf, old(buf));
    close();
   }
   have buf[9] == old(buf)[9] by deduce(buf + 9 == old(buf) + 9);
   apply(zlib_native_component_step(old(buf), 9, adler, sum2, buf[9]));
   let byte_9 = region(140).entry;
   step();
   step_until(assignment(sum2, 31).entry);
   step();
   have adler == at(byte_9, adler + buf[9] as uint32 as uint64) by close();
   have sum2 == at(byte_9, sum2 + (adler + buf[9] as uint32 as uint64)) by close();
   have to_integer(adler) == at(byte_9, to_integer(adler + buf[9] as uint32 as uint64)) by {
    rewrite(adler, at(byte_9, adler + buf[9] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 10) by {
    rewrite(to_integer(adler), at(byte_9, to_integer(adler + buf[9] as uint32 as uint64)));
    deduce(at(byte_9, to_integer(adler + buf[9] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), 10));
   }
   have to_integer(sum2) == at(byte_9, to_integer(sum2 + (adler + buf[9] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_9, sum2 + (adler + buf[9] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer(10) + adler_weighted_sum(old(buf), 10, 10) by {
    rewrite(to_integer(sum2), at(byte_9, to_integer(sum2 + (adler + buf[9] as uint32 as uint64))));
    deduce(at(byte_9, to_integer(sum2 + (adler + buf[9] as uint32 as uint64))) == to_integer(10) + adler_weighted_sum(old(buf), 10, 10));
   }
   have to_integer(adler) <= 1 + 255 * to_integer(10) by deduce(
    adler == at(byte_9, adler + buf[9] as uint32 as uint64),
    at(byte_9, to_integer(adler + buf[9] as uint32 as uint64)) <= 1 + 255 * to_integer(10)
   );
   have to_integer(sum2) <= 1415761 * to_integer(10) by deduce(
    sum2 == at(byte_9, sum2 + (adler + buf[9] as uint32 as uint64)),
    at(byte_9, to_integer(sum2 + (adler + buf[9] as uint32 as uint64))) <= 1415761 * to_integer(10)
   );
   step_until(assignment(adler, 32).entry);
   have buf + 10 == old(buf) + 10 by {
    rewrite(buf, old(buf));
    close();
   }
   have buf[10] == old(buf)[10] by deduce(buf + 10 == old(buf) + 10);
   apply(zlib_native_component_step(old(buf), 10, adler, sum2, buf[10]));
   let byte_10 = region(144).entry;
   step();
   step_until(assignment(sum2, 32).entry);
   step();
   have adler == at(byte_10, adler + buf[10] as uint32 as uint64) by close();
   have sum2 == at(byte_10, sum2 + (adler + buf[10] as uint32 as uint64)) by close();
   have to_integer(adler) == at(byte_10, to_integer(adler + buf[10] as uint32 as uint64)) by {
    rewrite(adler, at(byte_10, adler + buf[10] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 11) by {
    rewrite(to_integer(adler), at(byte_10, to_integer(adler + buf[10] as uint32 as uint64)));
    deduce(at(byte_10, to_integer(adler + buf[10] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), 11));
   }
   have to_integer(sum2) == at(byte_10, to_integer(sum2 + (adler + buf[10] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_10, sum2 + (adler + buf[10] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer(11) + adler_weighted_sum(old(buf), 11, 11) by {
    rewrite(to_integer(sum2), at(byte_10, to_integer(sum2 + (adler + buf[10] as uint32 as uint64))));
    deduce(at(byte_10, to_integer(sum2 + (adler + buf[10] as uint32 as uint64))) == to_integer(11) + adler_weighted_sum(old(buf), 11, 11));
   }
   have to_integer(adler) <= 1 + 255 * to_integer(11) by deduce(
    adler == at(byte_10, adler + buf[10] as uint32 as uint64),
    at(byte_10, to_integer(adler + buf[10] as uint32 as uint64)) <= 1 + 255 * to_integer(11)
   );
   have to_integer(sum2) <= 1415761 * to_integer(11) by deduce(
    sum2 == at(byte_10, sum2 + (adler + buf[10] as uint32 as uint64)),
    at(byte_10, to_integer(sum2 + (adler + buf[10] as uint32 as uint64))) <= 1415761 * to_integer(11)
   );
   step_until(assignment(adler, 33).entry);
   have buf + 11 == old(buf) + 11 by {
    rewrite(buf, old(buf));
    close();
   }
   have buf[11] == old(buf)[11] by deduce(buf + 11 == old(buf) + 11);
   apply(zlib_native_component_step(old(buf), 11, adler, sum2, buf[11]));
   let byte_11 = region(147).entry;
   step();
   step_until(assignment(sum2, 33).entry);
   step();
   have adler == at(byte_11, adler + buf[11] as uint32 as uint64) by close();
   have sum2 == at(byte_11, sum2 + (adler + buf[11] as uint32 as uint64)) by close();
   have to_integer(adler) == at(byte_11, to_integer(adler + buf[11] as uint32 as uint64)) by {
    rewrite(adler, at(byte_11, adler + buf[11] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 12) by {
    rewrite(to_integer(adler), at(byte_11, to_integer(adler + buf[11] as uint32 as uint64)));
    deduce(at(byte_11, to_integer(adler + buf[11] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), 12));
   }
   have to_integer(sum2) == at(byte_11, to_integer(sum2 + (adler + buf[11] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_11, sum2 + (adler + buf[11] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer(12) + adler_weighted_sum(old(buf), 12, 12) by {
    rewrite(to_integer(sum2), at(byte_11, to_integer(sum2 + (adler + buf[11] as uint32 as uint64))));
    deduce(at(byte_11, to_integer(sum2 + (adler + buf[11] as uint32 as uint64))) == to_integer(12) + adler_weighted_sum(old(buf), 12, 12));
   }
   have to_integer(adler) <= 1 + 255 * to_integer(12) by deduce(
    adler == at(byte_11, adler + buf[11] as uint32 as uint64),
    at(byte_11, to_integer(adler + buf[11] as uint32 as uint64)) <= 1 + 255 * to_integer(12)
   );
   have to_integer(sum2) <= 1415761 * to_integer(12) by deduce(
    sum2 == at(byte_11, sum2 + (adler + buf[11] as uint32 as uint64)),
    at(byte_11, to_integer(sum2 + (adler + buf[11] as uint32 as uint64))) <= 1415761 * to_integer(12)
   );
   step_until(assignment(adler, 34).entry);
   have buf + 12 == old(buf) + 12 by {
    rewrite(buf, old(buf));
    close();
   }
   have buf[12] == old(buf)[12] by deduce(buf + 12 == old(buf) + 12);
   apply(zlib_native_component_step(old(buf), 12, adler, sum2, buf[12]));
   let byte_12 = region(152).entry;
   step();
   step_until(assignment(sum2, 34).entry);
   step();
   have adler == at(byte_12, adler + buf[12] as uint32 as uint64) by close();
   have sum2 == at(byte_12, sum2 + (adler + buf[12] as uint32 as uint64)) by close();
   have to_integer(adler) == at(byte_12, to_integer(adler + buf[12] as uint32 as uint64)) by {
    rewrite(adler, at(byte_12, adler + buf[12] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 13) by {
    rewrite(to_integer(adler), at(byte_12, to_integer(adler + buf[12] as uint32 as uint64)));
    deduce(at(byte_12, to_integer(adler + buf[12] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), 13));
   }
   have to_integer(sum2) == at(byte_12, to_integer(sum2 + (adler + buf[12] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_12, sum2 + (adler + buf[12] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer(13) + adler_weighted_sum(old(buf), 13, 13) by {
    rewrite(to_integer(sum2), at(byte_12, to_integer(sum2 + (adler + buf[12] as uint32 as uint64))));
    deduce(at(byte_12, to_integer(sum2 + (adler + buf[12] as uint32 as uint64))) == to_integer(13) + adler_weighted_sum(old(buf), 13, 13));
   }
   have to_integer(adler) <= 1 + 255 * to_integer(13) by deduce(
    adler == at(byte_12, adler + buf[12] as uint32 as uint64),
    at(byte_12, to_integer(adler + buf[12] as uint32 as uint64)) <= 1 + 255 * to_integer(13)
   );
   have to_integer(sum2) <= 1415761 * to_integer(13) by deduce(
    sum2 == at(byte_12, sum2 + (adler + buf[12] as uint32 as uint64)),
    at(byte_12, to_integer(sum2 + (adler + buf[12] as uint32 as uint64))) <= 1415761 * to_integer(13)
   );
   step_until(assignment(adler, 35).entry);
   have buf + 13 == old(buf) + 13 by {
    rewrite(buf, old(buf));
    close();
   }
   have buf[13] == old(buf)[13] by deduce(buf + 13 == old(buf) + 13);
   apply(zlib_native_component_step(old(buf), 13, adler, sum2, buf[13]));
   let byte_13 = region(155).entry;
   step();
   step_until(assignment(sum2, 35).entry);
   step();
   have adler == at(byte_13, adler + buf[13] as uint32 as uint64) by close();
   have sum2 == at(byte_13, sum2 + (adler + buf[13] as uint32 as uint64)) by close();
   have to_integer(adler) == at(byte_13, to_integer(adler + buf[13] as uint32 as uint64)) by {
    rewrite(adler, at(byte_13, adler + buf[13] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 14) by {
    rewrite(to_integer(adler), at(byte_13, to_integer(adler + buf[13] as uint32 as uint64)));
    deduce(at(byte_13, to_integer(adler + buf[13] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), 14));
   }
   have to_integer(sum2) == at(byte_13, to_integer(sum2 + (adler + buf[13] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_13, sum2 + (adler + buf[13] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer(14) + adler_weighted_sum(old(buf), 14, 14) by {
    rewrite(to_integer(sum2), at(byte_13, to_integer(sum2 + (adler + buf[13] as uint32 as uint64))));
    deduce(at(byte_13, to_integer(sum2 + (adler + buf[13] as uint32 as uint64))) == to_integer(14) + adler_weighted_sum(old(buf), 14, 14));
   }
   have to_integer(adler) <= 1 + 255 * to_integer(14) by deduce(
    adler == at(byte_13, adler + buf[13] as uint32 as uint64),
    at(byte_13, to_integer(adler + buf[13] as uint32 as uint64)) <= 1 + 255 * to_integer(14)
   );
   have to_integer(sum2) <= 1415761 * to_integer(14) by deduce(
    sum2 == at(byte_13, sum2 + (adler + buf[13] as uint32 as uint64)),
    at(byte_13, to_integer(sum2 + (adler + buf[13] as uint32 as uint64))) <= 1415761 * to_integer(14)
   );
   step_until(assignment(adler, 36).entry);
   have buf + 14 == old(buf) + 14 by {
    rewrite(buf, old(buf));
    close();
   }
   have buf[14] == old(buf)[14] by deduce(buf + 14 == old(buf) + 14);
   apply(zlib_native_component_step(old(buf), 14, adler, sum2, buf[14]));
   let byte_14 = region(159).entry;
   step();
   step_until(assignment(sum2, 36).entry);
   step();
   have adler == at(byte_14, adler + buf[14] as uint32 as uint64) by close();
   have sum2 == at(byte_14, sum2 + (adler + buf[14] as uint32 as uint64)) by close();
   have to_integer(adler) == at(byte_14, to_integer(adler + buf[14] as uint32 as uint64)) by {
    rewrite(adler, at(byte_14, adler + buf[14] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 15) by {
    rewrite(to_integer(adler), at(byte_14, to_integer(adler + buf[14] as uint32 as uint64)));
    deduce(at(byte_14, to_integer(adler + buf[14] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), 15));
   }
   have to_integer(sum2) == at(byte_14, to_integer(sum2 + (adler + buf[14] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_14, sum2 + (adler + buf[14] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer(15) + adler_weighted_sum(old(buf), 15, 15) by {
    rewrite(to_integer(sum2), at(byte_14, to_integer(sum2 + (adler + buf[14] as uint32 as uint64))));
    deduce(at(byte_14, to_integer(sum2 + (adler + buf[14] as uint32 as uint64))) == to_integer(15) + adler_weighted_sum(old(buf), 15, 15));
   }
   have to_integer(adler) <= 1 + 255 * to_integer(15) by deduce(
    adler == at(byte_14, adler + buf[14] as uint32 as uint64),
    at(byte_14, to_integer(adler + buf[14] as uint32 as uint64)) <= 1 + 255 * to_integer(15)
   );
   have to_integer(sum2) <= 1415761 * to_integer(15) by deduce(
    sum2 == at(byte_14, sum2 + (adler + buf[14] as uint32 as uint64)),
    at(byte_14, to_integer(sum2 + (adler + buf[14] as uint32 as uint64))) <= 1415761 * to_integer(15)
   );
   step_until(assignment(adler, 37).entry);
   have buf + 15 == old(buf) + 15 by {
    rewrite(buf, old(buf));
    close();
   }
   have buf[15] == old(buf)[15] by deduce(buf + 15 == old(buf) + 15);
   apply(zlib_native_component_step(old(buf), 15, adler, sum2, buf[15]));
   let byte_15 = region(162).entry;
   step();
   step_until(assignment(sum2, 37).entry);
   step();
   have adler == at(byte_15, adler + buf[15] as uint32 as uint64) by close();
   have sum2 == at(byte_15, sum2 + (adler + buf[15] as uint32 as uint64)) by close();
   have to_integer(adler) == at(byte_15, to_integer(adler + buf[15] as uint32 as uint64)) by {
    rewrite(adler, at(byte_15, adler + buf[15] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 16) by {
    rewrite(to_integer(adler), at(byte_15, to_integer(adler + buf[15] as uint32 as uint64)));
    deduce(at(byte_15, to_integer(adler + buf[15] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), 16));
   }
   have to_integer(sum2) == at(byte_15, to_integer(sum2 + (adler + buf[15] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_15, sum2 + (adler + buf[15] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer(16) + adler_weighted_sum(old(buf), 16, 16) by {
    rewrite(to_integer(sum2), at(byte_15, to_integer(sum2 + (adler + buf[15] as uint32 as uint64))));
    deduce(at(byte_15, to_integer(sum2 + (adler + buf[15] as uint32 as uint64))) == to_integer(16) + adler_weighted_sum(old(buf), 16, 16));
   }
   have to_integer(adler) <= 1 + 255 * to_integer(16) by deduce(
    adler == at(byte_15, adler + buf[15] as uint32 as uint64),
    at(byte_15, to_integer(adler + buf[15] as uint32 as uint64)) <= 1 + 255 * to_integer(16)
   );
   have to_integer(sum2) <= 1415761 * to_integer(16) by deduce(
    sum2 == at(byte_15, sum2 + (adler + buf[15] as uint32 as uint64)),
    at(byte_15, to_integer(sum2 + (adler + buf[15] as uint32 as uint64))) <= 1415761 * to_integer(16)
   );
   step_until(loop.back_edge);
   have buf == at(before_block, buf) + 16 by close();
   have buf == old(buf) + 16u64 by close();
   have viewable(buf[0u64..len]) by {
    rewrite(len, 0u64);
    close();
   }
   have zlib_prefix_count(16u64, len) == 16 by { reveal(zlib_prefix_count(16u64, len)); close(); }
   have len == 0u64 or len == 16u64 by close();
   have len <= 16u64 by deduce(len == 0u64);
   have to_integer(len) == 0 by deduce(len == 0u64);
   have to_integer(len) <= 16 by deduce(to_integer(len) == 0);
   have 16u64 - len == 16u64 by { rewrite(len, 0u64); close(); }
   have buf == old(buf) + (16u64 - len) by {
    rewrite(16u64 - len, 16u64);
    deduce(buf == old(buf) + 16u64);
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), zlib_prefix_count(16u64, len)) by { rewrite(zlib_prefix_count(16u64, len), 16); close(); }
   have to_integer(sum2) == to_integer(zlib_prefix_count(16u64, len)) + adler_weighted_sum(old(buf), zlib_prefix_count(16u64, len), zlib_prefix_count(16u64, len)) by { rewrite(zlib_prefix_count(16u64, len), 16); close(); }
   have to_integer(adler) <= 1 + 255 * to_integer(zlib_prefix_count(16u64, len)) by { rewrite(zlib_prefix_count(16u64, len), 16); deduce(to_integer(adler) <= 1 + 255 * to_integer(16)); }
   have to_integer(sum2) <= 1415761 * to_integer(zlib_prefix_count(16u64, len)) by { rewrite(zlib_prefix_count(16u64, len), 16); deduce(to_integer(sum2) <= 1415761 * to_integer(16)); }
   have len <= 9223372036854775807u64 by deduce(len == 0u64);
   have 0 <= to_integer(len) by deduce(to_integer(len) == 0);
   have at(before_block, to_integer(len)) == 16 by close();
   have to_integer(len) < at(before_block, to_integer(len)) by deduce(to_integer(len) == 0, at(before_block, to_integer(len)) == 16);
  }
 }
 have len == 0u64 by {
  cases {
   len == 0u64 => { close(); }
   len == 16u64 => {
    have len >= 16u64 by { rewrite(len, 16u64); close(); }
    close();
   }
  }
 }
 have zlib_prefix_count(16u64, len) == 16 by { reveal(zlib_prefix_count(16u64, len)); close(); }
 have to_integer(adler) == 1 + adler_byte_sum(old(buf), 16) by { rewrite(16, zlib_prefix_count(16u64, len)); close(); }
 // Convert the count separately: the Integer coefficient has already folded.
 have to_integer(zlib_prefix_count(16u64, len)) == 16 by deduce(zlib_prefix_count(16u64, len) == 16);
 have adler_weighted_sum(old(buf), zlib_prefix_count(16u64, len), zlib_prefix_count(16u64, len)) == adler_weighted_sum(old(buf), 16, 16) by { rewrite(zlib_prefix_count(16u64, len), 16); close(); }
 have to_integer(sum2) == to_integer(16) + adler_weighted_sum(old(buf), 16, 16) by {
  rewrite(to_integer(sum2), to_integer(zlib_prefix_count(16u64, len)) + adler_weighted_sum(old(buf), zlib_prefix_count(16u64, len), zlib_prefix_count(16u64, len)));
  rewrite(adler_weighted_sum(old(buf), zlib_prefix_count(16u64, len), zlib_prefix_count(16u64, len)), adler_weighted_sum(old(buf), 16, 16));
  rewrite(to_integer(zlib_prefix_count(16u64, len)), 16);
  close();
 }
 // This original scalar loop exits immediately, but must retain A and B.
 step_until(loop(4).entry);
 loop {
  decreases to_integer(len);
  views buf[0u64..len];
  invariant len == 0u64;
  invariant to_integer(adler) == 1 + adler_byte_sum(old(buf), 16);
  invariant to_integer(sum2) == to_integer(16) + adler_weighted_sum(old(buf), 16, 16);
  maintain by { step(); step(); }
 }
 step_until(assignment(adler, 39).entry);
 apply(zlib_reduced_result(old(buf), 16, adler, sum2));
 have to_integer(16) == to_integer(16u64) by close();
 apply(adler_spec_checksum_bridge(old(buf), 16, 16u64, 1, 0));
}

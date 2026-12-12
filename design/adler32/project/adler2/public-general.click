// General public API composition; the harness checks all unchanged callee bodies.
import click::separation;
impl adler2::Adler32 {
    fn write_slice(&mut self, bytes: &[u8]) {
     requires (self.a as u32) <= 65520u32;
     requires (self.b as u32) <= 65520u32;
     owns self.a;
     owns self.b;
     views *bytes;
     ensures to_integer(self.a) == old(adler_spec_a_u64(bytes.as_ptr(), bytes.len(), old(to_integer((self.a as u32)))));
     ensures to_integer(self.b) == old(adler_spec_b_u64(bytes.as_ptr(), bytes.len(), old(to_integer((self.a as u32))), old(to_integer((self.b as u32)))));
     ensures self.a < 65521;
     ensures self.b < 65521;
     ensures (self.a as u32) <= 65520u32;
     ensures (self.b as u32) <= 65520u32;
     ensures forall (k: uint64) { k < bytes.len() implies bytes[k] == old(bytes[k]) };
    } by {
     // The computation states the uint64 specification at the slice's own length.
     step_until(function.exit);
     apply(adler_canonical_observation(self.a));
     apply(adler_canonical_observation(self.b));
     // The call writes only self.a and self.b, so each viewed byte is preserved across it.
     apply(separation::separate_star(memory(self.a), memory(self.b), memory(bytes[0u64..bytes.len()])));
     have contains(memory(self.a) * memory(self.b), statement(0).call(0).footprint) by close();
     apply(separation::contains_refl(memory(bytes[0u64..bytes.len()])));
     apply(separation::separate_restrict(memory(self.a) * memory(self.b), memory(bytes[0u64..bytes.len()]), statement(0).call(0).footprint, memory(bytes[0u64..bytes.len()])));
     have forall (k: uint64) { k < bytes.len() implies bytes[k] == old(bytes[k]) } by {
      intro(k) { intro() {
       have separate(statement(0).call(0).footprint, memory(bytes[k])) by close();
       have bytes[k] == at(statement(0).call(0).entry, bytes[k]) by { preserve(memory(bytes[k]), statement(0).call(0)); }
       close();
      } }
     }
     close();
    }
}

fn adler2::adler32_slice(data: &[u8]) -> u32 {
 views *data;
 ensures forall (k: uint64) { k < data.len() implies data[k] == old(data[k]) };
 ensures to_integer(result) == old(adler_spec_checksum_u64(data.as_ptr(), data.len(), 1, 0));
} by {
 step_until(statement(1).call(0).entry);
 have h.a == 1 by close();
 have h.b == 0 by close();
 have to_integer((h.a as u32)) == 1 by { rewrite(h.a, 1); close(); }
 have to_integer((h.b as u32)) == 0 by { rewrite(h.b, 0); close(); }
 let canonical_seed = statement(1).call(0).entry;
 step_until(statement(2).call(0).entry);
 have forall (k: uint64) { k < data.len() implies data[k] == old(data[k]) } by close();
 have to_integer(h.a) == old(adler_spec_a_u64(data.as_ptr(), data.len(), 1)) by {
  rewrite(1, at(canonical_seed, to_integer((h.a as u32))));
  close();
 }
 have to_integer(h.b) == old(adler_spec_b_u64(data.as_ptr(), data.len(), 1, 0)) by {
  rewrite(1, at(canonical_seed, to_integer((h.a as u32))));
  rewrite(0, at(canonical_seed, to_integer((h.b as u32))));
  close();
 }
 have 65536 * to_integer(h.b) + to_integer(h.a) == old(adler_spec_checksum_u64(data.as_ptr(), data.len(), 1, 0)) by {
  reveal(adler_spec_checksum_u64(data.as_ptr(), data.len(), 1, 0));
  rewrite(to_integer(h.a), old(adler_spec_a_u64(data.as_ptr(), data.len(), 1)));
  rewrite(to_integer(h.b), old(adler_spec_b_u64(data.as_ptr(), data.len(), 1, 0)));
  close();
 }
 step();
 have to_integer(statement(2).call(0).result) == 65536 * to_integer(h.b) + to_integer(h.a);
 have to_integer(statement(2).call(0).result) == old(adler_spec_checksum_u64(data.as_ptr(), data.len(), 1, 0)) by {
  rewrite(to_integer(statement(2).call(0).result), 65536 * to_integer(h.b) + to_integer(h.a));
  close();
 }
}

import click::utf8;
verifying "headers.rs";

// 58 is the ASCII colon. The first field contains no earlier colon.
// The second case identifies the exact two borrowed slices.
fn split_header(s: &str) -> (&str, &str) {
    views *s;
    ensures forall (j: usize) { j < result.0.len() implies s.as_ptr()[j] != 58u8 };
    ensures (result.0 == s and result.1.len() == 0u64) or
        (result.0.len() < s.len() and s.as_ptr()[result.0.len()] == 58u8 and
         result == (
             click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(
                 click::rust::str::as_bytes(s), 0u64, result.0.len())),
             click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(
                 click::rust::str::as_bytes(s), result.0.len() + 1u64, s.len()))));
} by {
    step_until(loop(0).entry);
    loop {
        decreases bytes.len() - i;
        invariant i <= bytes.len();
        invariant forall (j: usize) { j < i implies s.as_ptr()[j] != 58u8 };
        maintain by {
            step_until(read(0).entry);
            step();
            if bytes[i] == 58u8 {
                have bytes[i] == 58u8;
                have s.as_ptr()[i] == bytes[i];
                have s.as_ptr()[i] == 58u8;
                have s.as_ptr()[i] < 128u8;
                apply(utf8::ascii_boundaries(s.as_ptr(), s.len(), i));
                reveal(utf8::boundary(s.as_ptr(), s.len(), i));
                reveal(utf8::continuation(s.as_ptr()[i]));
                reveal(utf8::boundary(s.as_ptr(), s.len(), i + 1u64));
                reveal(utf8::continuation(s.as_ptr()[i + 1u64]));
                have i < s.len();
                let iteration = loop(0).head;
                step_until(function.exit);
                have result.0.len() == at(iteration, i);
                have result.0.len() < s.len();
                have forall (j: usize) { j < result.0.len() implies s.as_ptr()[j] != 58u8 } by {
                    rewrite(result.0.len(), at(iteration, i));
                    close();
                }
            } else {
                have s.as_ptr()[i] == bytes[i];
                have s.as_ptr()[i] != 58u8;
                have forall (j: usize) { j < ((i + 1u64) as usize) implies s.as_ptr()[j] != 58u8 } by {
                    intro(j) { intro() {
                        if j == i { rewrite(j, i); close(); } else {
                            have j < i;
                            instantiate(forall (k: usize) { k < i implies s.as_ptr()[k] != 58u8 }, j);
                            close();
                        }
                    } }
                }
            }
        }
    }
    have i == bytes.len();
    have bytes.len() == s.len();
    have i == s.len();
    have forall (j: usize) { j < s.len() implies s.as_ptr()[j] != 58u8 } by {
        rewrite(s.len(), i);
        close();
    }
}

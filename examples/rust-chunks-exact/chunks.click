import click::integer;
verifying "chunks.rs";

fn cover(bytes: &[u8]) -> usize {
    views bytes[0..bytes.len()];
    ensures result == bytes.len() % 4u64;
    ensures forall (k: usize) {
        k < bytes.len() implies bytes[k] == old(bytes[k])
    };
} by {
    step_until(loop(0).entry);
    loop {
        decreases iter.v.len();
        views bytes[0..bytes.len()];
        invariant tail.len() == bytes.len() % 4u64;
        invariant iter.chunk_size == 4u64;
        invariant iter.v.len() <= bytes.len() - bytes.len() % 4u64;
        invariant iter.v.as_ptr() == bytes.as_ptr() + (bytes.len() - bytes.len() % 4u64 - iter.v.len());
        initialize by {
            have bytes.len() % 4u64 <= bytes.len();
            close();
        }
        maintain by {
            if 4u64 <= iter.v.len() {
                have bytes.len() % 4u64 <= bytes.len();
                have to_integer(bytes.len() - bytes.len() % 4u64 - iter.v.len()) + 4 <= to_integer(bytes.len());
                have to_integer((bytes.len() - bytes.len() % 4u64 - iter.v.len()) + 4u64) <= to_integer(bytes.len());
                have to_integer(bytes.len() - bytes.len() % 4u64 - iter.v.len()) < to_integer(bytes.len());
                have to_integer(bytes.len() - bytes.len() % 4u64 - iter.v.len()) + 4 <= 18446744073709551615;
                have (bytes.as_ptr() + (bytes.len() - bytes.len() % 4u64 - iter.v.len())) + 4u64 == bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64 - iter.v.len()) + 4u64);
                step_until(loop(0).back_edge);
                have (bytes.len() - bytes.len() % 4u64 - at(region(38).entry, iter.v.len())) + 4u64 == bytes.len() - bytes.len() % 4u64 - iter.v.len();
                have iter.v.as_ptr() == bytes.as_ptr() + (bytes.len() - bytes.len() % 4u64 - iter.v.len());
                have iter.v.len() < at(region(38).entry, iter.v.len()) by {
                    have iter.v.len() == at(region(38).entry, iter.v.len()) - 4u64;
                    have 4 <= to_integer(at(region(38).entry, iter.v.len()));
                    apply(click::integer::uint64_subtract_to_integer(at(region(38).entry, iter.v.len()), 4u64));
                    have to_integer(iter.v.len()) == to_integer(at(region(38).entry, iter.v.len()) - 4u64);
                    have to_integer(iter.v.len()) < to_integer(at(region(38).entry, iter.v.len())) by {
                        deduce(
                            to_integer(iter.v.len()) == to_integer(at(region(38).entry, iter.v.len()) - 4u64),
                            to_integer(at(region(38).entry, iter.v.len()) - 4u64) == to_integer(at(region(38).entry, iter.v.len())) - to_integer(4u64)
                        );
                    }
                    close();
                }
                have tail.len() == bytes.len() % 4u64 implies iter.chunk_size == 4u64 implies
                    iter.v.as_ptr() == bytes.as_ptr() + (bytes.len() - bytes.len() % 4u64 - iter.v.len()) by {
                    intro() { intro() { close(); } }
                }
            } else {
                step(); step(); step();
            }
        }
    }
    step_until(function.exit);
    have forall (k: usize) {
        k < bytes.len() implies bytes[k] == old(bytes[k])
    } by { intro() { intro() { close(); } } }
    close();
}

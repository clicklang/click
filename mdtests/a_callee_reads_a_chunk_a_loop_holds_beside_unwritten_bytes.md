# A callee reads a chunk a loop holds beside unwritten bytes

The loop's `views chunk[0..16]` is part of what the caller lent, so the bytes
it passes on are none of the unwritten ones at `zz`.

```c filename=a_callee_reads_a_chunk_a_loop_holds_beside_unwritten_bytes.c
unsigned char first_of_four(const unsigned char *p) { return p[0]; }
unsigned int sum(const unsigned char *bytes, unsigned long length, unsigned long start, unsigned char *zz) {
    const unsigned char *chunk = bytes + start;
    unsigned int total = 0;
    unsigned long done = 0;
    while (done <= 12) {
        total = total + first_of_four(chunk + done);
        done = done + 4;
    }
    return total;
}
```

```click
verifying "a_callee_reads_a_chunk_a_loop_holds_beside_unwritten_bytes.c";
uint8 first_of_four(const uint8* p) {
    views p[0..4];
    ensures result == p[0];
}
uint32 sum(const uint8* bytes, uint64 length, uint64 start, uint8* zz) {
    owns uninitialized(zz[0..4]);
    requires start <= length;
    requires 16 <= to_integer(length - start);
    views bytes[0..length];
    ensures result == result;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 16 - to_integer(done);
        views chunk[0..16];
        invariant done <= 16u64;
        maintain by {
            have done <= 12u64;
            have done + 4 <= 16 by { deduce(done <= 12u64); }
            let head = statement(3).statement(0).entry;
            step_until(loop.back_edge);
            have done == at(head, done) + 4;
            have at(head, done) <= 12u64;
            have done <= 16u64 by { deduce(done == at(head, done) + 4, at(head, done) <= 12u64); }
            have 0 <= 16 - done by { deduce(done == at(head, done) + 4, at(head, done) <= 12u64); }
            have 16 - done < 16 - at(head, done) by { deduce(done == at(head, done) + 4, at(head, done) <= 12u64); }
        }
    }
}
```

```expect
pass
```

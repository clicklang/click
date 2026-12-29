verifying "fields.rs";

import click::rust::vec;

fn vector_fields::count(x: u32) -> usize {
    ensures result == 1u64;
}

fn vector_fields::len(log: vector_fields::Log) -> usize {
    consumes Vec<u32>(log.entries);
    requires vec::len(log.entries) == 1u64;
    ensures result == 1u64;
}

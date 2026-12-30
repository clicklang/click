verifying "logs.rs";

// A struct owns what its fields own. Dropping one frees its vectors, so
// no function here can return a vector it wrapped and dropped.
fn struct_vectors::discard<T>(x: T) {
    consumes T(x);
    requires Destruct::ready<T>(x);
}

fn struct_vectors::wrapped(v: Vec<u32>) {
    consumes Vec<u32>(v);
}

fn struct_vectors::dropped(log: struct_vectors::Log) {
    consumes struct_vectors::Log(log);
}

fn struct_vectors::discarded(log: struct_vectors::Log) {
    consumes Vec<u32>(log.entries);
}

fn struct_vectors::boxed(v: Vec<u32>) {
    consumes Vec<u32>(v);
}

fn struct_vectors::replaced(a: Vec<u32>, b: Vec<u32>) -> struct_vectors::Log {
    consumes Vec<u32>(a);
    consumes Vec<u32>(b);
    produces Vec<u32>(result.entries);
    ensures result.entries == b;
}

fn struct_vectors::one_arm(v: Vec<u32>, early: bool) -> u32 {
    consumes Vec<u32>(v);
    ensures result >= 1;
}

// The vector left behind is dropped at the exit.
fn struct_vectors::left(pair: struct_vectors::Pair) -> Vec<u32> {
    ensures result == old(pair.left);
}

// A by-value struct and a result move their vectors with no clause.
fn struct_vectors::opened(log: struct_vectors::Log) -> Vec<u32> {
    ensures result == old(log.entries);
}

fn struct_vectors::both(pair: struct_vectors::Pair) {
    consumes Vec<u32>(pair.left);
    consumes Vec<u32>(pair.right);
}

// The option's own resource is folded before the drop takes it.
fn struct_vectors::optional(v: Vec<u32>) {
    consumes Vec<u32>(v);
} by {
    fold(Option<Vec<u32>>(Option<Vec<u32>>::Some(v)));
}

fn struct_vectors::count(x: u32) -> usize {
    ensures result == 1u64;
}

// `drop` consumes what the end of the scope would.
fn struct_vectors::explicit(v: Vec<u32>) {
    consumes Vec<u32>(v);
}

fn struct_vectors::released<T>(x: T) {
    consumes T(x);
    requires Destruct::ready<T>(x);
}

import click::cpp::span_state::{span_state};
verifying "t.cpp";
bool probe(H& x, const H& y) {
    owns x; views y;
    owns state: span_state(&x.s as (uint8*));
    ensures state.count == old(state.count);
    ensures old(state.count) == 0u64 implies result;
}

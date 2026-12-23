import click::cpp::vector_state::{vector_state};
verifying "t.cpp";
extern void wipe(std::vector<unsigned char>& p) { owns (&p as (uint8*))[0..24]; }
bool probe(std::vector<unsigned char>& x) {
    owns (&x as (uint8*))[0..24];
    owns state: vector_state(&x);
    ensures old(state.length) == 0u64 implies result;
}

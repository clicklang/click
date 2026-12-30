// The selected atomic_int projection has four bytes on x86-64 Linux.
// Only the library can supply an initialized cell.
abstract resource atomic_cell(p: void*) {
    field value: int32;
    owns (p as (uint8*))[0..4];
}

int32 atomic_exchange(union __click_atomic_int* object, int32 desired) {
    owns c: atomic_cell(object);
    atomic c;
    ensures result == old(c.value);
    ensures c.value == desired;
}

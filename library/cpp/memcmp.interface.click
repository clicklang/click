import click::bytes;

int32 memcmp(const void* first, const void* second, unsigned long bytes) {
    views (first as (const uint8*))[0..bytes];
    views (second as (const uint8*))[0..bytes];
    requires forall (k: uint64) { k < bytes implies defined((first as (const uint8*))[k]) and defined((second as (const uint8*))[k]) };
    ensures bytes::comparison(first as (const uint8*), second as (const uint8*), bytes, result);
}

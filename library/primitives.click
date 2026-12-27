type type;
type any;

// A snapshot of a half-open byte range, including initialization and
// provenance. Numeric byte equality alone cannot establish this equality.
type Representation;
function representation(data: uint8[], lo: uint64, hi: uint64) -> Representation;

abstract resource mutex_guard(mutex: void*);
abstract resource mutex_live(mutex: void*);
abstract resource mutex_use(mutex: void*);
abstract resource publisher(flag: void*);
abstract resource subscriber(flag: void*);
abstract resource authority();
abstract resource allocation(base: Pointer, bytes: int32);

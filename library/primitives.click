type type;
type any;

abstract resource mutex_guard(mutex: void*);
abstract resource mutex_live(mutex: void*);
abstract resource mutex_use(mutex: void*);
abstract resource publisher(flag: void*);
abstract resource subscriber(flag: void*);
abstract resource authority();
abstract resource allocation(base: Pointer, bytes: int32);

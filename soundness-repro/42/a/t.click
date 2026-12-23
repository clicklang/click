target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
int32 peek(atomic_int* flag) { ensures result == 0; }
int32 boom() { ensures result == 0; }

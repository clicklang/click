target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
int32 peek(atomic_int* flag) { requires flag != 0; ensures result == 0; }
int32 live(atomic_int* flag) { requires flag != 0; ensures result == 0; }

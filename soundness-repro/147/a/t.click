target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
void* w(void* p) { owns *(p as (int32 *)); }
int32 get() { ensures result == 0; }
int32 run(int32* p) { owns *p; ensures result == 0; }
int32 start() { owns g; ensures result == 0; }

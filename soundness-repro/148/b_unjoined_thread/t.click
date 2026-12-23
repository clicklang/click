target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
extern void may(int32* x) throws int32 { owns x[0]; }
void* w(void* p) { owns *(p as (int32 *)); }
int32 f(int32* x) throws int32 { owns x[0]; }

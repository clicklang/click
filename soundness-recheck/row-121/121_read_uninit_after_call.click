verifying "121_read_uninit_after_call.c";
extern void lose(int32* p) { consumes *p; produces uninitialized(*p); }
int32 f(int32* p) { consumes *p; produces uninitialized(*p); ensures 0 == 0; }

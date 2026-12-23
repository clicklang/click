verifying "a.c";
extern void both(int32* p, int32* q) { owns *p; produces q[0..1]; }
int32 f(int32* p, int32* q) { owns *p; produces q[0..1]; requires separate(memory(q[0..1]), memory(p[0..1])); requires *p == 5; ensures result == 5; }

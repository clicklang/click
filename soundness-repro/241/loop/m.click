verifying "m.c";
extern void take(uint8* q) { owns q[0..1]; produces (q + 2147483000)[0..1000]; }
extern void give(uint8* q) { consumes (q + 2147483000)[0..1000]; }
extern void put(uint8* p) { owns p[0..1000]; ensures p[5] == 9u8; }
int32 mid(uint8* q, int32 n) { requires 0 <= n; requires separate(memory((q + 2147483000)[0..1000]), memory(q[0..1])); owns q[0..1]; ensures result == 1; } by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= n; decreases n - i; } }

verifying "t.c";
void f(struct rc* d, uint8* s) { consumes uninitialized(*d); views s[0..8]; produces *d; }

verifying "st_store.c";
int32 f(int32** a, int32* q) { owns a[0..2]; ensures result == 0 or result == 1; } 

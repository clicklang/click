verifying "332_char_gc_6.c";
int32 f(int32 i) { requires i == 100; ensures defined((gc as (int32*)) + i); }

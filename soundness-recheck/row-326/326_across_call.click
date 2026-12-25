verifying "326_across_call.c";
int32 f(int32* y, int32 i) { ensures defined((y as (uint8*)) + i); ensures result == 0; }
int32 g() { ensures 0 == 1; } by { step(); have defined((&gx as (uint8*)) + 1000000) by close(); close(); }

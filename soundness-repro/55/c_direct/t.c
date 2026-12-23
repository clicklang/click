int32 run(int32 (*step)(int32), int32 x) { int32 r; r = step(x); return r; }

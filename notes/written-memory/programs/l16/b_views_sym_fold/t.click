verifying "t.c";
resource text(p: const uint8*, length: uint64) { owns p[0..length + 1u64]; }
int32 first(const uint8* s) { views text(s, 3u64); ensures 0 == 0; }
int32 run() { ensures 0 == 0; } by { step(); step(); fold(text(tmp, 3u64)); step_until(function.exit); close(); }

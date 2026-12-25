verifying "t.c";
resource text(p: const uint8*, length: int32) { owns p[0..length]; }
int32 first(const uint8* s) { views text(s, 4); ensures 0 == 0; }
int32 run() { ensures 0 == 0; }

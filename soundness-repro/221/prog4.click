verifying "prog4.c";
void g(uint8* p) { owns p[-1073741824..1073741824]; }
int32 f(uint8* p) { owns p[-1073741824..-1073741816]; owns p[0..1]; ensures result == 5; }
int32 run() { ensures result == 5; }

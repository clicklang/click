verifying "t.c";
resource whole(p: struct P*) { owns *p; }
resource by(p: uint8*) { owns p[0..8]; }
resource byu(p: uint8*) { owns uninitialized(p[0..8]); }
void f(struct P* p) { consumes uninitialized(*p); produces whole(p); ensures 0 == 0; } by { step_until(function.exit); fold(whole(p)); close(); }

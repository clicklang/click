import click::c::string;
verifying "t.c";
int32 set(struct s *p, uint8 *c) { owns *p; views c[0..1]; ensures result == 0; }
int32 g() { ensures result == 0 or result == 1; }
int32 h() { ensures result == 5; }

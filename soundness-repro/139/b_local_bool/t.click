import click::c::string;
verifying "t.c";
int32 g() { ensures result == 0 or result == 1; }

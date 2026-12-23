import click::c::string;
verifying "t.c";
int32 f() { ensures result == 1; } by { step_until(function.exit); close(); }

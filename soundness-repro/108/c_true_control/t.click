import click::c::string;
verifying "t.c";
int32 f() { ensures result == 1; } by { step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; } step_until(function.exit); close(); }

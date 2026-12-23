import click::c::stdio::{stream};
verifying "a.c";
int32 f() { owns hits; owns out: stream(stdout); ensures result == 0; }

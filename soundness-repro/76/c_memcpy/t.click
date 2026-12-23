import click::c::string;
verifying "t.c";
int caller(struct P* p, struct P* q) { owns *p; views *q; ensures result == 1; }

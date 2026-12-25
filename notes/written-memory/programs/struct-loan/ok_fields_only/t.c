struct rc { char c; int x; };
void cp(struct rc *d);
int f(struct rc *d) { cp(d); return d->x; }

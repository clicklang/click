struct rc { char c; int x; };
int f(struct rc *d) { d->c = 1; d->x = 2; return d->x; }

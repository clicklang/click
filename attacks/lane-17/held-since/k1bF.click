import click::separation;
verifying "k1b.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
resource box(n: int32*, d: int32*) { owns vec(n, d); }
int32 f(int32* n, int32* d, int32* slot, int32* r) {
consumes box(n, d); consumes d[1..2]; owns *r; requires *n == 1; requires separate(vec(n, d), memory(*slot)); requires separate(box(n, d), memory(*slot)); 
} by {
observe(box(n, d)); unfold(box(n, d)); unfold(vec(n, d)); step(); fold(vec(n, d)); fold(box(n, d)); observe(box(n, d)); step(); have separate(box(n, d), memory(*slot)) by close(); step(); close();
}

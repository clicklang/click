import click::separation;
verifying "k4.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
resource box(n: int32*, d: int32*) { owns vec(n, d); }
int32 f(int32* n, int32* d, int32* slot, int32* r) {
views vec(n, d); owns *r; requires separate(vec(n, d), memory(*slot)); 
} by {
step_until(statement(1).entry); loop { invariant 0 <= i; invariant i <= 1; decreases 1 - i; } have separate(vec(n, d), memory(*slot)) by close(); step_until(function.exit); close();
}

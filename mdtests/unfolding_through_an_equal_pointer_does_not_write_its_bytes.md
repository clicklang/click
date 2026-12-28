# Unfolding through an equal pointer does not write its bytes

`p` and `z` are one unwritten buffer. Folding and unfolding `buf(z)` names the
bytes `z[0..4]` without writing them, so `z[1]` is still unwritten. Compiled
with optimization, `main` can return 0.

```c filename=t.c
int f(unsigned char *p, unsigned char *z)
{
	int r = z[1];
	int k = 0;
	if (r < 5) k = k + 1;
	if (r >= 5) k = k + 1;
	return k;
}
int main(void) { unsigned char a[4]; return f(a, a); }
```

```click
resource buf(q: uint8*) { owns uninitialized(q[0..4]); }
verifying "t.c";
int32 f(uint8* p, uint8* z) {
    owns uninitialized(p[0..4]);
    requires z == p;
    ensures result == 1;
} by {
    fold(buf(z));
    unfold(buf(z));
}
int32 main() {
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```

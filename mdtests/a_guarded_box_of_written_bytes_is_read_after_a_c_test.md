# A guarded box of written bytes is read after a C test

The control for
`mdtests/a_c_test_does_not_make_a_guarded_resource_written.md`: `owns p[0..1]`
says that the bytes are written.

```c filename=t.c
int g(int *q) { if (!q) return 0; int r = *q; return r; }
```

```click
verifying "t.c";
resource box(p: int32*) { if p != 0 { owns p[0..1]; } }
int32 g(int32* q) { owns box(q); ensures result == result; } by { if q == 0 { step_until(function.exit); close(); } else { unfold(box(q)); step_until(function.exit); fold(box(q)); close(); } }
```

```expect
pass
```

# A member's address passed to a call is written by name

The caller owes `y + i == y` where `y` is the argument. Its expansion writes
the argument as `&gs.b`, whether the record is global, local or nested.

```c filename=member.c
struct pair { int a; int b; };
struct outer { int head; struct pair in; };
struct pair gs;
struct outer go;
int take(int *y, int i) { return 0; }
int global(void) { return take(&gs.b, 0); }
int first(void) { return take(&gs.a, 0); }
int nested(void) { return take(&go.in.b, 0); }
int local(void) { struct pair l; return take(&l.b, 0); }
int element(void) { int a[4]; return take(a + 2, 0); }
```

```click
verifying "member.c";
int32 take(int32* y, int32 i) { requires y + i == y; requires i == 0; ensures result == 0; }
int32 global() { ensures result == 0; }
int32 first() { ensures result == 0; }
int32 nested() { ensures result == 0; }
int32 local() { ensures result == 0; }
int32 element() { ensures result == 0; }
```

```expect
pass
```

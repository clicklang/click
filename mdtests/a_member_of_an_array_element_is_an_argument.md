# The address of a member of an array element is an argument

The caller owes `y + i == y` where `y` is the argument, so its expansion
writes the address of a member of an element, of a parameter or of a global.

```c filename=m.c
struct i2 { int a; int b; };
struct o { int h; struct i2 in; struct i2 arr[2]; };
struct o go;
int take(int *y, int i) { return 0; }
int ptr(struct o *p, int k) { return take(&p->arr[k].b, 0); }
int glob1(void) { return take(&go.arr[1].a, 0); }
```

```click
verifying "m.c";
int32 take(int32* y, int32 i) { requires y + i == y; requires i == 0; ensures result == 0; }
int32 ptr(struct o* p, int32 k) { requires 0 <= k and k < 2; views *p; ensures result == 0; }
int32 glob1() { ensures result == 0; }
```

```expect
pass
```

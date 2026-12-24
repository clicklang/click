# A static pointer defined in another file counts elements

Linking resolves the initializer where the pointer is defined.

```c filename=data.c
static int a[8] = { 1, 2, 3, 4, 5, 6, 7, 8 };
int *p = a + 4;
```

```c filename=main.c
extern int *p;
int main(void) { return *p; }
```

```click
verifying "data.c";
verifying "main.c";

int32 main() {
    ensures result == 5;
}
```

```expect
pass
```

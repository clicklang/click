# Null initializers preserve the full pointer type of each field

```c filename=slots.c
struct node;
struct slots {
    struct node ***links;
    unsigned short *values;
};
static const struct slots empty = { 0, 0 };

struct node ***empty_links(void) { return empty.links; }
unsigned short *empty_values(void) { return empty.values; }
```

```click
verifying "slots.c";

struct node ***empty_links() { ensures result == 0; }
uint16 *empty_values() { ensures result == 0; }
```

```expect
pass
```

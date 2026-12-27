# A bound on a global's byte is written back as the source wrote it

A proof found from a fact about one byte of a global cites that fact in
source form, `(&count as (uint8 *))[2] <= 1u8`. The address is named from the
global's own slot, whether the global is `static` or visible to other files.

```c filename=bytes.c
int count;
static int hidden;
_Bool flag;

int look(void) { return 0; }
int look_hidden(void) { return 0; }

void fill(unsigned char *c) { *c = 1; }
int set(void) { fill((unsigned char *)&flag); return 0; }
```

```click
verifying "bytes.c";

int32 look() {
    views (&count as (uint8 *))[0..4];
    requires (&count as (uint8 *))[2] <= 1u8;
    ensures (&count as (uint8 *))[2] <= 3u8;
}

int32 look_hidden() {
    views (&hidden as (uint8 *))[0..4];
    requires (&hidden as (uint8 *))[2] <= 1u8;
    ensures (&hidden as (uint8 *))[2] <= 3u8;
}

void fill(uint8* c) {
    owns c[0..1];
    ensures c[0] == 1u8;
}

int32 set() {
    owns flag;
    ensures (&flag as (uint8 *))[0] == 1u8;
}
```

```expect
pass
```

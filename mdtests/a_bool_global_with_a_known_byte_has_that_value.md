# A `_Bool` global with a known byte has that value

A read of a `_Bool` global tests its byte against zero, and an integer result
converts that test. When the byte is known to be 1, the result is 1 at every
integer type. The proof search used to plan a `rewrite` by the bare condition
`1 != 0` here, which is not an equation, and stopped with an internal error.

```c filename=known_byte.c
_Bool flag;

void fill(unsigned char *byte) { *byte = 1; }

int filled(void) { fill((unsigned char *)&flag); return flag; }

int as_int(void) { return flag; }
long as_long(void) { return flag; }
unsigned as_unsigned(void) { return flag; }
unsigned long as_unsigned_long(void) { return flag; }
unsigned char as_byte(void) { return flag; }
short as_short(void) { return flag; }
```

```click
verifying "known_byte.c";

void fill(uint8* byte) {
    owns byte[0..1];
    ensures byte[0] == 1u8;
}

int32 filled() {
    owns (&flag as (uint8 *))[0..1];
    ensures result == 1;
}

int32 as_int() {
    views flag;
    requires (&flag as (uint8 *))[0] == 1u8;
    ensures result == 1;
    ensures 1 <= result;
}

int64 as_long() {
    views flag;
    requires (&flag as (uint8 *))[0] == 1u8;
    ensures result == (1 as int64);
}

uint32 as_unsigned() {
    views flag;
    requires (&flag as (uint8 *))[0] == 1u8;
    ensures result == (1 as uint32);
}

uint64 as_unsigned_long() {
    views flag;
    requires (&flag as (uint8 *))[0] == 1u8;
    ensures result == (1 as uint64);
}

uint8 as_byte() {
    views flag;
    requires (&flag as (uint8 *))[0] == 1u8;
    ensures result == 1u8;
}

int16 as_short() {
    views flag;
    requires (&flag as (uint8 *))[0] == 1u8;
    ensures result == (1 as int16);
}
```

```expect
pass
```

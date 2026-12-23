# A character constant has type `int`

C11 6.4.4.4p10 gives a character constant type `int`, not `char`, so its size
is 4 and an object of its type holds 300.

```c filename=constant.c
int size(void) { return sizeof('a'); }
int stored(void) {
    __typeof__('a') x = 300;
    return x;
}
int byte(const unsigned char *s) {
    return s[0] == 'a';
}
```

```click
verifying "constant.c";
int32 size() { ensures result == 4; }
int32 stored() { ensures result == 300; }
int32 byte(const uint8* s) {
    views s[0..1];
    ensures s[0] == 97 implies result == 1;
}
```

```expect
pass
```

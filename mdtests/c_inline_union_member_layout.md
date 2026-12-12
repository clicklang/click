# A struct can contain an inline union with array and pointer members

The union's size and alignment both follow the pointer member. Reading
the following length field checks how the union contributes to record layout.

```c filename=main.c
struct string_storage {
    char prefix;
    union {
        char idata[1];
        char *pdata;
    } c_string;
    long len;
};

_Static_assert(sizeof(struct string_storage) == 24, "inline union size");
_Static_assert(__builtin_offsetof(struct string_storage, c_string) == 8, "inline union alignment");
_Static_assert(__builtin_offsetof(struct string_storage, len) == 16, "following field");

long stored_length(const struct string_storage *s) {
    return s->len;
}
```

```click
verifying "main.c";

int64 stored_length(const struct string_storage *s) {
    views s->len;
    ensures result == s->len;
}
```

```expect
pass
```

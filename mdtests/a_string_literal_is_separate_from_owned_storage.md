# A string literal is separate from owned storage

A literal can share storage with another literal, but not with an object the
function declares or with memory it owns and may write.

```c filename=a_string_literal_is_separate_from_owned_storage.c
int apart(const char *a, const char *b) { return a == b; }
int local(void) {
    char bytes[3] = {97, 98, 0};
    return apart(bytes, "ab");
}
int owned(char *p) {
    const char *own = "ab";
    p[0] = 1;
    return own[0];
}
```

```click
verifying "a_string_literal_is_separate_from_owned_storage.c";

int32 apart(const char *a, const char *b) {
    requires separate(memory(a[0..3]), memory(b[0..3]));
    ensures result == 0;
}

int32 local() { ensures result == 0; }

int32 owned(char *p) {
    owns p[0..3];
    ensures result == 97;
}
```

```expect
pass
```

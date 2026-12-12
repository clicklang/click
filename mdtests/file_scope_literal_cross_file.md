# A global pointer keeps its defining file's literal across translation units

The data file defines a mutable pointer. Reassigning it preserves the
original literal, including the trailing zero. The other file has its
own file-scope literal and a function-local literal.

```c filename=data.c
const char *hex = "0" "a";
```

```c filename=reader.c
extern const char *hex;
static const char *const other = "x";

int main(void) {
    const char *saved = hex;
    hex = "z";
    return saved[1] + saved[2] + other[0] + hex[0];
}
```

```click
verifying "data.c";
verifying "reader.c";

int32 main() {
    ensures result == 339;
    ensures old(hex) == data::static.string_literal(0);
    ensures other == reader::static.string_literal(0);
    ensures hex == main.string_literal(0);
}
```

```expect
pass
```

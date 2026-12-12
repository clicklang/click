# A global character pointer cannot write its literal

```c filename=literal_write.c
char *text = "abc";
int main(void) {
    text[0] = 'A';
    return 0;
}
```

```click
verifying "literal_write.c";

int32 main() {
    ensures result == 0;
}
```

```expect
fail: invalid memory access
```

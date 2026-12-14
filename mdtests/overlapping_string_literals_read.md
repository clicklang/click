# Reading two possibly overlapping string literals

```c filename=bytes.c
int32 read_two() {
    uint8* first = "hello";
    uint8* second = "ello";
    return first[1] == second[0];
}
```

```click
target "x86_64-unknown-linux-gnu";
mode "kernel";
verifying "bytes.c";

int32 read_two() {
    ensures result == 1;
}
```

```expect
pass
```

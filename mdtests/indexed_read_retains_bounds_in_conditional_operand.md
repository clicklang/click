# An indexed read keeps its guard inside an arithmetic operand

```c filename=operand.c
int32 sum(int32* data, int32 n, int32 i, int32 flag) {
    return (flag ? data[i] : 0) + 1;
}
```

```click
verifying "operand.c";

int32 sum(int32* data, int32 n, int32 i, int32 flag) {
    views data[0..n];
    requires flag == 0;
    requires i < 0;
    ensures result == 1;
} by {
    step() {
        requires flag != 0 implies 0 <= i and i < n by close();
        requires defined((if flag != 0 { data[i] } else { 0 }) + 1) by close();
    }
    close();
}
```

```expect
pass
```

# A final proof if inside with still needs a shared continuation

```c filename=proof_split.c
int run(int flag) { int a = 0; return a; }
```

```click
verifying "proof_split.c";
resource leaf() { field model: int32; }
resource slot() { owns child: leaf(); }
int32 run(int32 flag) {
    owns r: slot();
    ensures result == 0;
} by {
    with(r) {
        if flag != 0 { step(); } else {}

    }
}
```

```expect
fail: the arms of this proof `if` end at different program points, so they cannot rejoin
```

# Both returned arms close independently

```c filename=id.c
int id(int x) { return x; }
```
```click
verifying "id.c";
int32 id(int32 x) {
    ensures result == x;
} by {
    step();
    if x == 0 { finish(); close(); } else { finish(); close(); }
    have result == x;
}
```
```expect
fail: no `if` arm reaches the continuation
```

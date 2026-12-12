# Reveal leaves a post-return if able to rejoin
```c filename=probe.c
int probe(int x) { return 7; }
```
```click
verifying "probe.c";

function id(n: int32) -> int32 { n }

int32 probe(int32 x) {
    ensures result == 7;
} by {
    step();
    if x == 0 {
        reveal(id(x));
        have x == x by close();
    } else {
        have x == x by close();
    }
    have x == x by close();
    close();
}
```

```expect
pass
```

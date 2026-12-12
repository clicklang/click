# A middle case returns while its neighbors join

```c filename=pick.c
int pick(int tag) { return 5; }
```

```click
verifying "pick.c";

int pick(int tag) {
    requires tag == 0 or tag == 1 or tag == 2;
    ensures result == 5;
} by {
    cases ensuring { fact tag != 1; } {
        tag == 0 => { have tag != 1; },
        tag == 1 => { step(); close(); },
        tag == 2 => { have tag != 1; },
    }
    have tag != 1;
    step();
    close();
}
```

```expect
pass
```

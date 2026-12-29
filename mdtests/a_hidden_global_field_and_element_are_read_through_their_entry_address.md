# A hidden global field and element are read through their entry address

A local hides the global of its name. What a call wrote to the global's member
or element is stated through the address the name had at function entry.

```c filename=hidden_objects.c
struct pair { int a; int b; };
struct pair s;
int t[4];
void set(void) { s.b = 5; t[2] = 6; }
int f(void) {
    int s = 1;
    int t = 2;
    set();
    return s + t;
}
```

```click
verifying "hidden_objects.c";

void set() {
    owns s;
    owns t[0..4];
    ensures s.b == 5;
    ensures t[2] == 6;
}

int32 f() {
    owns s;
    owns t[0..4];
    ensures result == 3;
} by {
    step();
    step();
    step();
    step();
    step();
    have old(&s)->b == 5 by close();
    have load<int32>(old(&t[2])) == 6 by close();
    have address(old(&t)) == address(old(&t[0])) by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```

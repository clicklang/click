# A proof `if` inside a `branch` arm exports its interface

The proof `if` joins through its own interface. Only the `c == 0` case
proves `x == 0 or c == 0`. The outer `branch` cannot export that fact from
the joined proof state.

```c filename=branch.c
int32 pick(int32 a, int32 c) {
 int32 x = 0;
 if (a) x = 1;
 return x;
}
```
```click
verifying "branch.c";
int32 pick(int32 a, int32 c) {
 ensures result == 0 or c == 0 or result == 1 by {
 step();
 step();
 branch ensuring {
  fact x == 0 or c == 0;
 } {
     true => {
      step();
      if c == 0 ensuring {} then {
       have x == 0 or c == 0;
      } else {
       have 0 <= x;
      }
     }
     false => {
      have x == 0 or c == 0;
     }
 }
 }
}
```

```expect
fail: `branch ensuring` did not establish fact `x == 0 or c == 0`
```

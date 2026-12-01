# A proof `if` inside a `branch` arm rejoins at the join

Each proof `if` declares an `ensuring` interface. The first ends its
`branch` arm, so the enclosing `branch` checks its own interface on the
joined state. The second rejoins before another tactic in its arm.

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
 ensures 0 <= result and result <= 1 by {
 step();
 step();
 branch ensuring {
  fact 0 <= x;
  fact x <= 1;
 } {
     true => {
      step();
      if c == 0 ensuring { fact 0 <= x; fact x <= 1; } then {
       have 0 <= x;
       have x <= 1;
      } else {
       have 0 <= x;
       have x <= 1;
      }
     }
     false => {
      if c == 0 ensuring { fact 0 <= x; } then {
       have 0 <= x;
      } else {
       have 0 <= x;
      }
      have x <= 1;
     }
 }
 }
}
```

```expect
pass
```

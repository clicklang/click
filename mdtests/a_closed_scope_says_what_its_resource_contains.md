# A closed scope says what its resource contains

Opening a resource publishes that it contains each part of its body, and a
step in the scope can end those facts. Closing the scope publishes them again
for the resource it folds, so an unrelated call or a write in the scope does
not lose them.

```c filename=a_closed_scope_says_what_its_resource_contains.c
void use(int *r);
void call(int *p, int *q, int *r) { use(r); }
void write(int *p, int *q) { *p = 0; }
```

```click
verifying "a_closed_scope_says_what_its_resource_contains.c";

resource cell(x: int32*) { owns x[0..1]; }
resource vec(p: int32*, q: int32*) { owns *p; owns q[0..*p]; }

extern void use(int32* r) { owns cell(r); ensures 0 == 0; }

void call(int32* p, int32* q, int32* r) {
  owns vec(p, q);
  owns cell(r);
} by {
  with (vec(p, q)) { step(); }
  have contains(vec(p, q), memory(q[0..*p])) by { close(); }
  have contains(vec(p, q), memory(*p)) by { close(); }
  step_until(function.exit);
  close();
}

void write(int32* p, int32* q) {
  consumes vec(p, q);
  ensures 0 == 0;
} by {
  with (vec(p, q)) { step(); }
  have contains(vec(p, q), memory(*p)) by { close(); }
  step_until(function.exit);
  close();
}
```

```expect
pass
```

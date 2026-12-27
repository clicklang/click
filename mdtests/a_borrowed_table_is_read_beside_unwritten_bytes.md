# A borrowed table is read beside unwritten bytes

```c filename=callback.c
struct node { int value; };
struct callbacks { void (*invoke)(void); };
void update(struct node *p, const struct callbacks *cb, unsigned char *spare) {
    p->value = 1;
    cb->invoke();
}
```
```click
verifying "callback.c";
contract void Callback() { ensures 1 == 1; }
resource node_cell(p: struct node*) { owns p->value; }
resource callback_table(cb: const struct callbacks*) {
    views cb->invoke;
    fact Callback(cb->invoke);
}
void update(struct node* p, const struct callbacks* cb, uint8* spare) {
    owns uninitialized(spare[0..4]);
    owns p->value;
    views callback_table(cb);
    ensures p->value == 1;
} by {
    with(callback_table(cb)) {
        have separate(memory(cb->invoke), memory(p->value));
        step();
        have separate(statement(0).footprint, memory(cb->invoke)) by {
            deduce(separate(memory(cb->invoke), memory(p->value)));
        }
        have cb->invoke == at(statement(0).entry, cb->invoke) by {
            close();
        }
        step_until(function.exit);
    }
    close();
}
```
```expect
pass
```

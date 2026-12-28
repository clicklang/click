# A subscriber may not state a value the publication protects

The publisher may write `c->data` until this function loads the flag, so the
contract may not require the value it has at entry.

```c filename=publication_contract_states_an_entry_value_rejected.c
#include <pthread.h>
#include <stdatomic.h>
struct channel { atomic_int ready; int data; };
void leave(struct channel *c) {
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "publication_contract_states_an_entry_value_rejected.c";
resource payload(c: struct channel*) { owns c->data; }
void leave(struct channel *c) {
    consumes subscriber(&c->ready, payload(c));
    requires c->data == 5;
} by {
    step();
    close();
}
```

```expect
fail: the contract of `leave` uses the value `c->data` had at entry, but `leave` neither owns nor views that memory then
```

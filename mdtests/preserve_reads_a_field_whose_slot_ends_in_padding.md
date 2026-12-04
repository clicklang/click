# Preserve reads a field whose slot ends in padding

A scalar field's memory runs to the next field or to the end of its struct.
When padding follows the field, `memory(b->length)` is wider than the field's
value. `preserve` selects the observation from the goal's reads, at the start
of that range, so the padding does not hide it. This covers a plain read, a
byte read, and definedness.

```c filename=padded.c
struct buffer {
    int *data;
    int length;
};

struct tagged {
    unsigned char tag;
    int *data;
};

void clear(struct buffer *b, int *q) { *q = 0; }

void retag(struct tagged *t, int *q) { *q = 0; }
```

```click
verifying "padded.c";

void clear(struct buffer* b, int32* q) {
    owns *b;
    owns *q;
    requires defined(b->length);
    ensures b->length == old(b->length);
} by {
    have separate(memory(*b), memory(*q)) by { close(); }
    have contains(memory(*b), memory(b->length)) by { close(); }
    have separate(memory(b->length), memory(*q)) by { close(); }
    step();
    have separate(statement(0).footprint, memory(b->length)) by {
        deduce(separate(memory(b->length), memory(*q)));
    }
    have defined(b->length) by {
        preserve(memory(b->length), statement(0));
    }
    have b->length == at(statement(0).entry, b->length) by {
        preserve(memory(b->length), statement(0));
    }
    step();
    close();
    close(); close(); close(); close();
}

void retag(struct tagged* t, int32* q) {
    owns *t;
    owns *q;
    ensures t->tag == old(t->tag);
} by {
    have separate(memory(*t), memory(*q)) by { close(); }
    have contains(memory(*t), memory(t->tag)) by { close(); }
    have separate(memory(t->tag), memory(*q)) by { close(); }
    step();
    have separate(statement(0).footprint, memory(t->tag)) by {
        deduce(separate(memory(t->tag), memory(*q)));
    }
    have t->tag == at(statement(0).entry, t->tag) by {
        preserve(memory(t->tag), statement(0));
    }
    step();
    close();
    close(); close(); close(); close();
}
```

```expect
pass
```

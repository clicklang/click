# Two contracted calls join at a loop exit

Both calls establish `p->shade == 0` at their own call sites. The loop's
`ensuring` clause carries that fact from both breaks to the joined exit.

```c filename=paint.c
struct node { int32 shade; };

void repaint(struct node* p) {
    int32 next = 0;
    p->shade = next;
}

void paint(struct node* p, int32 flag) {
    while (true) {
        if (flag == 0) {
            repaint(p);
            break;
        } else {
            repaint(p);
            break;
        }
    }
}
```

```click
verifying "paint.c";

void repaint(struct node* p) {
    owns p->shade;
    ensures p->shade == 0;
}

void paint(struct node* p, int32 flag) {
    owns p->shade;
    ensures p->shade == 0;
} by {
    loop ensuring { fact p->shade == 0; } {
        decreases 0;
        owns p->shade;
        maintain by {
            if flag == 0 { step(); step(); step(); }
            else { step(); step(); step(); }
        }
    }
    step();
    close();
}
```

```expect
pass
```

# A loop opens a resource beside unwritten bytes

```c filename=one_cell.c
struct node { int32 shade; };

int32 inspect(struct node* p, unsigned char *spare) {
    int32 seen = 0;
    while (true) {
        if (p == 0)
            break;
        seen = p->shade;
        break;
    }
    return 0;
}
```

```click
verifying "one_cell.c";

spec enum Cell {
    Missing,
    Red(struct node*),
    Black(struct node*),
}

resource cell_at(p: struct node*) {
    field model: Cell;
    match model {
        Cell::Missing => { fact p == 0; },
        Cell::Red(identity) => {
            owns identity->shade;
            fact p != 0;
            fact p == identity;
        },
        Cell::Black(identity) => {
            owns identity->shade;
            fact p != 0;
            fact p == identity;
        },
    }
}

int32 inspect(struct node* p, uint8* spare) {
    owns uninitialized(spare[0..4]);
    owns x: cell_at(p);
    ensures result == 0;
    ensures x.model == old(x.model);
} by {
    step();
    step();
    loop {
        decreases 0;
        owns x: cell_at(p);
        invariant x.model == old(x.model);

        maintain by {
            match x.model {
                Cell::Missing => {
                    have Cell::Missing == old(x.model) by {
                        rewrite(Cell::Missing, x.model);
                        close();
                    }
                    unfold(x);
                    let x = fold(cell_at(p), { model: Cell::Missing });
                    have x.model == old(x.model) by {
                        rewrite(x.model, Cell::Missing);
                        close();
                    }
                    step();
                    step();
                },
                Cell::Red(identity) => {
                    have Cell::Red(identity) == old(x.model) by {
                        rewrite(Cell::Red(identity), x.model);
                        close();
                    }
                    unfold(x);
                    step();
                    step();
                    step();
                    let x = fold(cell_at(p), { model: Cell::Red(identity) });
                    have x.model == old(x.model) by {
                        rewrite(x.model, Cell::Red(identity));
                        close();
                    }
                    step();
                },
                Cell::Black(identity) => {
                    have Cell::Black(identity) == old(x.model) by {
                        rewrite(Cell::Black(identity), x.model);
                        close();
                    }
                    unfold(x);
                    step();
                    step();
                    step();
                    let x = fold(cell_at(p), { model: Cell::Black(identity) });
                    have x.model == old(x.model) by {
                        rewrite(x.model, Cell::Black(identity));
                        close();
                    }
                    step();
                },
            }
        }
    }
    step();
    close();
}
```

```expect
pass
```

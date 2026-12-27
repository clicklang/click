import click::separation;
import click::integer;

resource marked_list(node: struct node*) {
    if node != 0 {
        owns allocation(node, sizeof(struct node));
        owns *node;
        fact aligned(node, 8);
        let next: struct node* where aligned(next, 8) and node->word == address(next) + (node->word & 1) and ((node->word & ~1) as (struct node *)) == next;
        owns marked_list(next);
    }
}

verifying "list_empty.c";
verifying "list_prepend.c";
verifying "list_mark.c";
verifying "list_is_marked.c";
verifying "list_next.c";
verifying "list_count_live.c";
verifying "list_destroy.c";
verifying "list_pipeline.c";

struct node* list_empty() {
    produces marked_list(result);

    ensures result == 0;
    ensures aligned(result, 8);
}

struct node* list_prepend(int32 value, struct node* tail) {
    requires aligned(tail, 8);
    consumes marked_list(tail);
    produces marked_list(result);

    ensures result == tail or result != 0;
    ensures aligned(result, 8);
} by {
    step_until(statement(1).entry);
    if node == 0 {
        step_until(function.exit);
    } else {
        // The list is null or held, so its pointer has an integer value.
        step_until(statement(3).entry);
        if tail == 0 {
            step();
        } else {
            let { next: rest } = unfold(marked_list(tail));
            step();
            fold(marked_list(tail));
        }
        step_until(function.exit);
        have aligned(tail, 8) by close();
        have result->word == address(tail) by close();
        have (result->word & 1) == 0u64 by {
            rewrite(result->word, address(tail));
            deduce(aligned(tail, 8));
        }
        have result->word == address(tail) + (result->word & 1) by {
            rewrite((result->word & 1), 0u64);
            rewrite(result->word, address(tail));
            close();
        }
        have (result->word & ~1) == address(tail) by {
            rewrite(result->word, address(tail));
            deduce(aligned(tail, 8));
        }
        have ((result->word & ~1) as (struct node *)) == tail by {
            close();
        }
        fold(marked_list(result));
    }
}

void list_mark(struct node* node) {
    requires node != 0;
    owns marked_list(node);

    ensures (node->word & 1) != 0;
} by {
    let { next: child } = unfold(marked_list(node));
    step_until(function.exit);
    have node->word == (at(function.entry, node->word) | 1u64) by close();
    have (address(child) & 1u64) == 0u64 by deduce(aligned(child, 8));
    have at(function.entry, node->word) == (address(child) | (at(function.entry, node->word) & 1u64)) by {
        apply(integer::uint64_or_masked(address(child), at(function.entry, node->word), 1u64));
    }
    have (at(function.entry, node->word) & ~1) == address(child) by {
        deduce(
            (address(child) & 1u64) == 0u64,
            at(function.entry, node->word) == (address(child) | (at(function.entry, node->word) & 1u64))
        );
    }
    have (node->word & ~1) == address(child) by {
        have (node->word & ~1) == (at(function.entry, node->word) & ~1) by {
            rewrite(node->word, at(function.entry, node->word) | 1u64);
            close();
        }
        rewrite(node->word & ~1, at(function.entry, node->word) & ~1);
        close();
    }
    have node->word == (address(child) | 1u64) by {
        rewrite(node->word, at(function.entry, node->word) | 1u64);
        deduce(
            (address(child) & 1u64) == 0u64,
            at(function.entry, node->word) == (address(child) | (at(function.entry, node->word) & 1u64))
        );
    }
    have node->word == address(child) + (node->word & 1) by {
        rewrite(node->word, address(child) | 1u64);
        apply(integer::uint64_or_disjoint(address(child), 1u64));
    }
    have ((node->word & ~1) as (struct node *)) == child by close();
    fold(marked_list(node));
    have (node->word & 1) != 0 by {
        rewrite(node->word, at(function.entry, node->word) | 1u64);
        close();
    }
}

int32 list_is_marked(struct node* node) {
    requires node != 0;
    views marked_list(node);

    ensures result == 0 or result == 1;
} by {
    observe(marked_list(node));
}

struct node* list_next(struct node* node) {
    requires node != 0;
    views marked_list(node);

    ensures address(result) == (node->word & ~1);
    ensures aligned(result, 8);
} by {
    observe(marked_list(node));
    step_until(function.exit);
    have address(result) == (node->word & ~1) by {
        deduce(
            aligned(result, 8),
            node->word == address(result) + (node->word & 1)
        );
    }
}

uint32 list_count_live(struct node* node) {
    decreases marked_list(node);
    owns marked_list(node);
} by {
    if node == 0 {
        step_until(function.exit);
    } else {
        let { next: child } = unfold(marked_list(node));
        step_until(statement(1).entry);
        step();
        have separate(statement(1).region(0).footprint, memory(node->word)) by {
            close();
        }
        have load<Pointer>(&node->word) == at(statement(1).entry, load<Pointer>(&node->word)) by {
            close();
        }
        have ((node->word & ~1) as (struct node *)) == child by { close(); }
        have separate(marked_list(child), memory(node->word)) by { close(); }
        step();
        have contains(at(statement(1).region(1).entry, marked_list(child)), statement(1).region(1).footprint) by { close(); }
        apply(separation::contains_refl(memory(node->word)));
        apply(separation::separate_restrict(at(statement(1).region(1).entry, marked_list(child)), memory(node->word), statement(1).region(1).footprint, memory(node->word)));
        have load<Pointer>(&node->word) == at(statement(1).call(list_count_live, 0).entry, load<Pointer>(&node->word)) by {
            close();
        }
        have ((node->word & ~1) as (struct node *)) == child by { close(); }
        step();
        branch {
            true => {
                step();
                // The masked pointer also carries the provenance of the load.
                // Use the preserved load to cite the original witness equality.
                have ((node->word & ~1) as (struct node *)) == child by {
                    rewrite(
                        load<Pointer>(&node->word),
                        at(function.entry, load<Pointer>(&node->word))
                    );
                    rewrite(at(function.entry, ((node->word & ~1) as (struct node *))), child);
                    close();
                }
                fold(marked_list(node));
            }
            false => {}
        }
        step();
        fold(marked_list(node));
    }
}

void list_destroy(struct node* node) {
    decreases marked_list(node);
    consumes marked_list(node);
} by {
    if node == 0 {
        unfold(marked_list(node));
        step_until(function.exit);
    } else {
        unfold(marked_list(node));
        step_until(function.exit);
    }
}

int32 list_pipeline(int32 first, int32 second) {
    ensures result == 0;
}

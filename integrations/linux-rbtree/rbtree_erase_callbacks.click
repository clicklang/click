verifying "inputs/lib/rbtree.c";
import "rbtree_model.click";
import click::integer;

contract void AugmentRotate(struct rb_node* old, struct rb_node* new) {
    requires new != 0; ensures 1 == 1;
}
contract void ErasePropagate(struct rb_node* node, struct rb_node* stop) {
    ensures 1 == 1;
}

contract void EraseCopy(struct rb_node* node, struct rb_node* successor) {
    requires node != 0;
    requires successor != 0;
    ensures 1 == 1;
}

resource erase_callbacks(augment: const struct rb_augment_callbacks*) {
    views *augment;
    fact ErasePropagate(augment->propagate);
    fact EraseCopy(augment->copy);
    fact AugmentRotate(augment->rotate);
}

void dummy_propagate(struct rb_node* node, struct rb_node* stop) {
    ensures 1 == 1;
} by { step_until(function.exit); close(); }
void dummy_copy(struct rb_node* old, struct rb_node* new) {
    requires old != 0;
    requires new != 0;
    ensures 1 == 1;
} by { step_until(function.exit); close(); }
void dummy_rotate(struct rb_node* old, struct rb_node* new) {
    requires new != 0;
    ensures 1 == 1;
} by { step_until(function.exit); close(); }

theorem dummy_propagate_contract() {
    ensures ErasePropagate(&dummy_propagate) by { reveal(ErasePropagate(&dummy_propagate)); close(); }
}
theorem dummy_copy_contract() {
    ensures EraseCopy(&dummy_copy) by { reveal(EraseCopy(&dummy_copy)); close(); }
}
theorem dummy_rotate_contract() {
    ensures AugmentRotate(&dummy_rotate) by { reveal(AugmentRotate(&dummy_rotate)); close(); }
}


// Shared by the unlink and color-repair proofs.
void rb_set_parent(struct rb_node* rb, struct rb_node* p) {
    owns rb->__rb_parent_color;
    requires aligned(p, 8);
    ensures rb->__rb_parent_color == ((old(rb->__rb_parent_color) & 1) | address(p));
    ensures rb->__rb_parent_color == (old(rb->__rb_parent_color) & 1) + address(p);
    ensures aligned(p, 8) implies ((rb->__rb_parent_color & ~3) as (struct rb_node *)) == p;
    ensures ((rb->__rb_parent_color & ~3) as (struct rb_node *)) == p;
} by {
    have aligned(p, 2) by deduce(aligned(p, 8));
    have aligned(p, 4) by deduce(aligned(p, 8));
    step_until(function.exit);
    have (address(p) & 7u64) == 0u64 by close();
    apply(click::integer::uint64_mask_subset(address(p), 7u64, 1u64));
    apply(click::integer::uint64_or_masked(address(p), old(rb->__rb_parent_color), 1u64));
    have ((old(rb->__rb_parent_color) & 1u64) | address(p)) == (address(p) | (old(rb->__rb_parent_color) & 1u64)) by {
        apply(click::integer::uint64_or_commute(old(rb->__rb_parent_color) & 1u64, address(p)));
        close();
    }
    have rb->__rb_parent_color == ((old(rb->__rb_parent_color) & 1) | address(p)) by close();
}

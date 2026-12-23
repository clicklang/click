spec enum Tag { Zero, One, }
function index(t: Tag) -> int32 { match t { Tag::Zero => 0, Tag::One => 1, } }
theorem every_tag_is_zero(p: int32*, q: int32*, a: Tag) {
    requires exists (t: Tag) { separate(memory(p[index(t)]), memory(q[0])) };
    requires forall (t: Tag) { separate(memory(p[index(t)]), memory(q[0])) implies index(t) == 0 };
    ensures index(a) == 0 by {
        let w = obtain(exists (t: Tag) { separate(memory(p[index(t)]), memory(q[0])) });
        instantiate(forall (t: Tag) { separate(memory(p[index(t)]), memory(q[0])) implies index(t) == 0 }, a);
        close();
    }
}
theorem consequence(p: int32*, q: int32*) {
    requires exists (t: Tag) { separate(memory(p[index(t)]), memory(q[0])) };
    requires forall (t: Tag) { separate(memory(p[index(t)]), memory(q[0])) implies index(t) == 0 };
    ensures false by { apply(every_tag_is_zero(p, q, Tag::One)); reveal(index(Tag::One)); close(); }
}

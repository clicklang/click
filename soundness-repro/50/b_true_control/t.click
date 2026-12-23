spec enum Tag { Zero, One, }
function index(t: Tag) -> int32 { match t { Tag::Zero => 0, Tag::One => 1, } }
theorem some_tag_is_zero(p: int32*, q: int32*) {
    requires exists (t: Tag) { separate(memory(p[index(t)]), memory(q[0])) };
    requires forall (t: Tag) { separate(memory(p[index(t)]), memory(q[0])) implies index(t) == 0 };
    ensures exists (t: Tag) { index(t) == 0 } by {
        let w = obtain(exists (t: Tag) { separate(memory(p[index(t)]), memory(q[0])) });
        instantiate(forall (t: Tag) { separate(memory(p[index(t)]), memory(q[0])) implies index(t) == 0 }, w);
        witness(w);
        close();
    }
}

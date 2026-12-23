spec enum Tag { Zero, One, }
function index(t: Tag) -> int32 { match t { Tag::Zero => 0, Tag::One => 1, } }
theorem this_tag_is_zero(z: int32, a: Tag) {
    requires [index(a)] == [z];
    requires forall (t: Tag) { [index(t)] == [z] implies index(t) == 0 };
    ensures index(a) == 0 by {
        instantiate(forall (t: Tag) { [index(t)] == [z] implies index(t) == 0 }, a);
        close();
    }
}

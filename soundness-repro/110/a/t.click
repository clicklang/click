spec enum Tag { Zero, One, }
function index(t: Tag) -> int32 { match t { Tag::Zero => 0, Tag::One => 1, } }
function flag(t: Tag) -> Bool { match t { Tag::Zero => false, Tag::One => true, } }
theorem every_tag_is_zero(z: Bool, a: Tag) {
    requires exists (t: Tag) { [flag(t)] == [z] };
    requires forall (t: Tag) { [flag(t)] == [z] implies index(t) == 0 };
    ensures index(a) == 0 by {
        let w = obtain(exists (t: Tag) { [flag(t)] == [z] });
        instantiate(forall (t: Tag) { [flag(t)] == [z] implies index(t) == 0 }, a);
        close();
    }
}

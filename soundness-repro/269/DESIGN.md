# Row 269: one mechanism for 269 and most of 72 (lane 8's reasoning, not a prototype)

- A call that produces a named resource stamps that instance with the call's effect point. Unfolding it dates the cells it exposes at that stamp. Nothing lists the memory, so recursion is no problem.
- 269: `y` read after `unfold(cells(&y, 1))` is named at `give`'s effect, so the 7 from `take` no longer matches.
- 72: the same stamp is the "state the fact was true in" of lane 17's prototype, extended by "or last changed at", since a store can change what a held resource covers with no call.
- 41: the caller holds nothing and gets nothing back, so there is no instance to stamp. It needs lane 18's rule.
- Cost to watch: arena and red-black tree proofs rely on values surviving a consume and produce of the same resource. They would need the contract to state them, or a rule that a resource produced from a consumed one keeps its stamp when the call wrote nothing in it. Number of proofs unknown.
- Verifier-design: fast part; one stamp per instance, read by the instance's own key at unfold; no scan; no facts read.

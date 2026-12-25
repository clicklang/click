# Struct extents, alone on master

`on-master-7cd2653e01.patch` is one commit for master 7cd2653e01. It repairs a
regression from #7927: a resource that owns `*p` with one clause and reads its
extent from a later field lost its separations at any write.

On lane 12's generated programs (`attacks/lane-12/lost-separations`), against
master 7cd2653e01: 211 more verify and none is lost. 114 that master refuses
are still refused, among them the ten that are right to be refused.

Unit tests, gate mdtests, example projects, both audits and the attack set are
clean against that master. `pr-text.md` has the results.

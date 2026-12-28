ROW 330 (SEVERE) byte pointers. Prototype only (lane 1, ~221 lines incl. switches, local).
(a) compare with held memory in exact bytes; (b) a + no memory held: p != 0; (c) a + no memory held: contract must say the position is inside (`requires defined(p + n)`).
Only (c) refuses every false program; (a) and (b) leave the wrong result provable.
Losses: 9,609 test/example files (4,982 accepted): (a) 0, (c) 2 (void * steps with nothing said); one more test's message changes. cJSON 0, json-c 0.
Everyday: `(char *)p + 16` or container_of with nothing held needs the new clause in (c); with the struct held, fine.
Cost to solve first: `b + n * 4`, n unsigned 64-bit, over held ints refused in all three (way round in (c): defined clause).
Changes the documented rule (memory-model.md, undefined-behavior.md). RECOMMEND (a)+(c), on lane 27's ec644722d. C++ too (std::byte*).
Not run: linux-rbtree, Bitcoin, gate, speed.

verifying "p.c";
authorized resource tk(o: int32*) { field s: int32; }
void h(int32* o) { owns *o; owns authority(tk(o)); requires 0 <= *o and *o < 50; requires count(tk(o)) < 50; requires *o == count(tk(o)); ensures *o == count(tk(o)); produces a: tk(o); } by { let a = create(tk(o), { s: 1 }); let b = create(tk(o), { s: 2 }); step(); step_until(function.exit); close(); }
int32 g(int32* o) { owns *o; owns authority(tk(o)); requires *o == count(tk(o)); requires *o == 5; requires count(tk(o)) == 5; produces a: tk(o); ensures result == 6; } by { let { a: a } = step(h); have count(tk(o)) == 6; have *o == 6; step_until(function.exit); close(); }

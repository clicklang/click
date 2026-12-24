# Row 302: a quantified pointer is taken to miss a local whose address the C never takes

False claims accepted on master 8bb2308a: `a2`, `b1`, `b2`, `e1`, `e2`.
`d1` is `a2` where the C takes `&i`; master refuses it.
`o4` is another false claim master accepts; `w1` and `o2` are refused there.

`prototype.patch` (on master 69dcb9fbf2) stops treating a local as unaddressed
when the Click source writes its name under `&`. It refuses `a2`, `e1`, `o4` and
`w1`. It still proves the `forall` in `b1`, `b2`, `e2` and `o1`, which nothing
applies at `&i`. It has no tests, and C++ and Rust references are not checked.

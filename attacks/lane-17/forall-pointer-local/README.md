# Row 302: a quantified pointer is taken to miss a local whose address the C never takes

False claims accepted on master 8bb2308a: `a2`, `b1`, `b2`, `e1`, `e2`.
`d1` is `a2` where the C takes `&i`; master refuses it.

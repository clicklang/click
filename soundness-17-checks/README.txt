3802 small programs that Click should accept: about pointers kept across calls,
loops, stores and frees. Each verified both on 3f0a570af6 and with an unfinished
stricter rule for comparisons (4e11711749). They were generated and labelled
correct by their generator, not reviewed one by one. All are data for a check of
lost verdicts, not tests of the gate.

  python3 run.py CLICK JOBS before.json alu alfu ali lt t1 cl m80
  python3 compare.py before.json after.json

m80 is the set made for 3f0a570af6.

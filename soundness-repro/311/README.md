Reproduced on master ecbb36261e.

    $ click capture && click verify a.click
    assumptions: a::mu -> extern: a::mg<u32>
    2 selected proofs verified

The claims are false: `run.rs` compiles the same `a.rs` with a `main`, and `run.txt` is
what it prints.

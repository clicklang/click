# Row 377 against C++ and Rust loops

Generators for false programs with correct twins. Each writes one project per
program, and `truth` (name, 1 for correct and 0 for wrong, loop, free, use).

- `cpp.py`: 952 C++ programs. A `while` pass frees the block a local points
  into, and the next pass or the code after the loop uses the local.
- `rust.py`: 52 safe Rust loops over boxes, half with a wrong result claim.

Run a generator in an empty directory, then `run.sh BIN`, then `tab.py BIN`.
`run.sh` names the paths of one machine; set them first. A program verifies if
any of its sidecars does.

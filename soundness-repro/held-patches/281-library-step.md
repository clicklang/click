# 281, step part (lane 7), on top of #7750 at 7febf154e0

In `SpecDefinitions::element_width` (src/surface.rs), replace the arm whose guard is
`parameter.has_abstract_size() && !self.stand_in_elements.contains(parameter.name())` with:

```rust
ProgramType::Parameter(parameter)
    if !(parameter.has_abstract_size()
        && self.stand_in_elements.contains(parameter.name())) =>
{
    let name = parameter.name();
    return Err(if parameter.has_abstract_size() {
        format!(
            "a pointer to the type parameter `{name}` has no known step: the size of `{name}` differs between its instances"
        )
    } else {
        format!(
            "a pointer to `{name}` has no known step: Click does not know the size of `{name}`"
        )
    });
}
```

Do not make the matching change in `ContractSegment::stored_element_width`: `views *p` over an Option is then refused.
Test `charon_a_pointer_to_a_library_type_has_no_known_step` (tests/rust_import.rs, 37 lines, nightly) is written in lane 7's
container only: for `&Option<u8>` and `&Vec<u8>`, `views *p; ensures *p == old(*p)` verifies and
`address(p + 1) == address(p) + 8u64` fails with "no known step"; for `&u64` both verify.

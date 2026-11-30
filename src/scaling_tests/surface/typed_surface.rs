use super::*;

/// A conjunction of `size` atoms, each a value claimed as a proposition.
fn conjunction(size: usize) -> super::super::SyntaxProposition {
    use super::super::SyntaxProposition;
    let atom = |number: usize| {
        SyntaxProposition::Value(super::super::SyntaxTerm::Binding(format!("a{number}")))
    };
    (1..size).fold(atom(0), |chain, number| {
        SyntaxProposition::And(Box::new(chain), Box::new(atom(number)))
    })
}

/// The atoms of a connective chain, visited iteratively.
fn atoms<'a, 's>(proposition: &'a SurfaceProposition<'s>) -> Vec<&'a SurfaceProposition<'s>> {
    let mut pending = vec![proposition];
    let mut atoms = Vec::new();
    while let Some(node) = pending.pop() {
        match node {
            SurfaceProposition::And(left, right) => {
                pending.push(right);
                pending.push(left);
            }
            atom => atoms.push(atom),
        }
    }
    atoms
}

#[test]
fn elaborating_written_syntax_borrows_it_at_every_size() {
    // Elaborating a written clause keeps each atom's Syntax as a borrow of
    // the clause: no atom is copied, whatever the clause's size.
    for size in [16, 256, 4096] {
        let written = conjunction(size);
        let surface = elaborate_connectives(&written);
        let atoms = atoms(&surface);
        assert_eq!(atoms.len(), size);
        assert!(atoms.iter().all(|atom| matches!(
            atom,
            SurfaceProposition::Untyped(std::borrow::Cow::Borrowed(_))
        )));
    }
}

#[test]
fn owning_a_built_proposition_is_linear_and_needs_no_deep_stack() {
    // A built proposition owns each atom once, and a long chain is owned
    // iteratively rather than by recursion over its depth.
    for size in [16, 1024, 10_000] {
        let written = conjunction(size);
        let owned = elaborate_connectives(&written).into_owned();
        let atoms = atoms(&owned);
        assert_eq!(atoms.len(), size);
        assert!(atoms.iter().all(|atom| matches!(
            atom,
            SurfaceProposition::Untyped(std::borrow::Cow::Owned(_))
        )));
    }
}

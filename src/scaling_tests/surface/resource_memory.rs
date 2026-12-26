// Scaling tests of which resources name memory (src/surface.rs).
use super::*;

/// A chain of `size` resources, each holding the next, beside as many that
/// hold nothing of it. Only the last body of the chain decides the answer.
fn chain(size: usize, end: &str) -> ResourceEnvironment {
    let mut source = String::from("abstract resource token(p: int32*);\n");
    source.push_str(&format!("resource link_0(p: int32*) {{ {end} }}\n"));
    for index in 1..size {
        source.push_str(&format!(
            "resource link_{index}(p: int32*) {{ owns link_{}(p); }}\n\
             resource other_{index}(p: int32*) {{ owns token(p); }}\n",
            index - 1
        ));
    }
    let file = parser::parse(&source).expect("resource chain parses");
    ResourceEnvironment::new(file.resource_definitions())
}

#[test]
fn naming_memory_is_linear_once_and_then_a_lookup() {
    let _session = crate::kernel::VerificationSession::enter();
    for (end, names_none) in [("owns token(p);", true), ("owns p[0..1];", false)] {
        let mut first = Vec::new();
        for size in [16, 64, 256] {
            let resources = chain(size, end);
            let top = format!("link_{}", size - 1);
            let (answer, work) = crate::instrumentation::measure_deterministic_work(|| {
                (resources.names_no_memory(&top), resources.holds_no_token(&top))
            });
            assert_eq!(answer, (names_none, !names_none));
            first.push(work / size);
            let (_, again) = crate::instrumentation::measure_deterministic_work(|| {
                assert!(resources.names_no_memory("other_1"));
                assert!(!resources.holds_no_token("other_1"));
                assert!(!resources.names_no_memory("undeclared"));
                assert!(!resources.holds_no_token("undeclared"));
            });
            assert_eq!(again, 0);
        }
        assert!(first.iter().all(|per| *per <= 8), "{first:?}");
    }
}

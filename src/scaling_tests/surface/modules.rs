// Scaling tests of src/surface/modules.rs.
use super::*;

/// Each branch imports the same set of resources. Count actual read-authority
/// checks, since counting files alone misses a walk over every imported body.
fn diamond_resource_checks(width: usize, resources: usize) -> usize {
    let shared = (0..resources)
        .map(|i| format!("resource cell{i}(p: int32*) {{ views p[0..1]; fact p[0] == 0; }}\n"))
        .collect::<String>();
    let mut modules = vec![ClickModuleSource::new("shared.click", shared, [])];
    let mut entry = String::new();
    let mut imports = Vec::new();
    for i in 0..width {
        let branch = format!("branch{i}.click");
        modules.push(ClickModuleSource::new(
            &branch,
            r#"import "shared.click";"#,
            ["shared.click".to_string()],
        ));
        entry.push_str(&format!("import \"{branch}\";\n"));
        imports.push(branch);
    }
    modules.push(ClickModuleSource::new("entry.click", entry, imports));
    let project = ClickProject::new("entry.click", modules);
    let before = validation::resource_fact_checks();
    let file = resolve_click_project(&project, &[]).expect("all branches import the same module");
    assert_eq!(file.resource_definitions().len(), resources);
    validation::resource_fact_checks() - before
}

#[test]
fn resource_facts_are_checked_once_per_definition_regardless_of_import_paths() {
    // The implicit library has only abstract resources. First grow the
    // shared definitions and the fan-out together, then just the fan-out.
    for (width, resources) in [(1, 1), (2, 2), (4, 4), (8, 4)] {
        assert_eq!(
            diamond_resource_checks(width, resources),
            resources,
            "width {width}"
        );
    }
}

/// Grow both the fan-out and the number of facts in the common dependency.
/// Every entry retains its own charge, even when validation happens once.
#[test]
fn sibling_summaries_share_import_checking_and_charge_each_sidecar() {
    let inputs = ProgramInputs::Bundle(vec![("one.c", "int32 identity(int32 x) { return x; }")]);
    for (siblings, facts) in [(1, 1), (2, 2), (4, 4), (8, 4)] {
        let shared = (0..facts)
            .map(|i| format!("resource cell{i}(p: int32*) {{ views p[0..1]; fact p[0] == 0; }}\n"))
            .collect::<String>();
        let project = |i| {
            let entry = format!("entry{i}.click");
            ClickProject::new(
                &entry,
                [
                    ClickModuleSource::new("shared.click", &shared, []),
                    ClickModuleSource::new(
                        &entry,
                        r#"import "shared.click";
                    verifying "one.c";
                    int32 identity(int32 x) { ensures result == x; }"#,
                        ["shared.click".to_string()],
                    ),
                ],
            )
        };
        project_summary(&project(0), &inputs).unwrap();
        let mut verifier = ProjectVerifier::for_siblings();
        let before = validation::resource_fact_checks();
        let mut cold = None;
        for i in 0..siblings {
            let entry = project(i);
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                verifier.summary(&entry, &inputs)
            });
            assert_eq!(result.unwrap().selected_proof_count, 1);
            assert!(work > 0);
            assert_eq!(work, *cold.get_or_insert(work));
        }
        let (summary, proofs) = verifier.verify_with_summary(&project(0), &inputs).unwrap();
        assert_eq!(summary.selected_proof_count, 1);
        assert_eq!(proofs.unwrap().len(), 1);
        assert_eq!(validation::resource_fact_checks() - before, facts);
    }
}

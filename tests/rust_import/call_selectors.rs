use super::*;

const SOURCE: &str = "pub struct Acc {\n    pub a: u16,\n}\nimpl Acc {\n    fn set(&mut self) {\n        self.a = 1;\n    }\n    pub fn run(&mut self) {\n        self.set();\n    }\n}\nfn put(x: &mut u16) {\n    *x = 1;\n}\npub fn free_run(x: &mut u16) {\n    put(x);\n}\n";

fn sidecar(method: &str) -> String {
    format!(
        "verifying \"borrow.rs\";
impl calls::Acc {{
    fn set(&mut self) {{ owns self.a; ensures self.a == 1; }}
    fn run(&mut self) {{ owns self.a; ensures self.a == 1; }} by {{
        step_until(function.exit);
        have self.a == at(statement(0).call(calls::Acc::{method}, 0).exit, self.a);
        close();
    }}
}}
fn calls::put(x: &mut u16) {{ owns *x; ensures *x == 1; }}
fn calls::free_run(x: &mut u16) {{ owns *x; ensures *x == 1; }} by {{
    step_until(function.exit);
    have *x == at(statement(0).call(calls::put, 0).exit, *x);
    close();
}}
"
    )
}

#[test]
fn a_call_selector_names_an_inherent_method_by_its_path() {
    let p = gate_fixtures::project("inherent-call-selector", SOURCE);
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar("set"), &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let error = ProgramVerificationSession::new_program_prepared(&sidecar("sett"), &prepared)
        .err()
        .expect("`run` makes no call of a method `sett`");
    let rendered = format!("{error:?} {error}");
    assert!(rendered.contains("Acc_I4_sett` 0 time(s)"), "{rendered}");
}

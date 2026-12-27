use super::*;

#[test]
fn nested_box_fields_keep_their_pointer_type_in_old_reads() {
    let artifact = include_bytes!(
        "../../design/charon-trial/generic-stack/.click/captures/generic_stack/stack.rs.ullbc"
    );
    let source = include_bytes!("../../design/charon-trial/generic-stack/stack.rs");
    let value: serde_json::Value = serde_json::from_slice(artifact).unwrap();
    let config = serde_json::from_value(value["crate_config"].clone()).unwrap();
    let sources = [("stack.rs".into(), source.to_vec())].into_iter().collect();
    let mut export =
        decode_crate(artifact, "stack.rs", source, Some(&config), Some(&sources)).unwrap();
    // Check the existing generic method alone; no instantiated caller or drop
    // contract is needed to observe the nested pointer field's layout.
    export
        .functions
        .retain(|function| function.name.ends_with("_A1_T_I4_size"));
    assert_eq!(export.functions.len(), 1);
    let (_, layouts) = lower(&export).unwrap();
    let stack = layouts
        .iter()
        .find(|(name, _)| name.ends_with("_I5_Stack_A1_T"))
        .expect("the generic stack layout")
        .1;
    // The link is the enum. Its Some field, not the link itself, has
    // the record pointer type that permits a projection through the box.
    let head = stack.field("head").unwrap();
    let link = head.rust_type().expect("the source type of head");
    let option = export.enums.iter().find(|ty| ty.name == link).unwrap();
    assert_eq!(option.generic.as_deref(), Some("Option"));
    let some = option.variants.iter().find(|v| v.name == "Some").unwrap();
    let [Type::Box { pointee }] = some.fields.as_slice() else {
        panic!("Some holds a box");
    };
    let Type::Record { name: node_name } = pointee.as_ref() else {
        panic!("the box retains its pointee record");
    };
    let next = layouts[node_name].field("next").unwrap();
    // `Node<T>` holds a `T`, so `next` is at its `offsetof` term.
    let node = layouts[node_name]
        .symbolic_layout()
        .expect("a symbolic layout");
    assert_eq!(
        next.offset(),
        crate::kernel::LayoutOffset::Field(node, node.field_index("next").unwrap())
    );
    assert_eq!(next.rust_type(), Some(link));
    assert_eq!(next.interface_type(), head.interface_type());
    let prepared = prepared_for_test(export).unwrap();
    // Name both payloads, keep the view of the nested field, and
    // compare the complete second link with its entry value.
    let source = r#"
        verifying "stack.rs";
        resource two_nodes<T>(link: Option<Box<generic_stack::Node<T>>>) {
            field first: Box<generic_stack::Node<T>>;
            field second: Box<generic_stack::Node<T>>;
            views first.next;
            fact link == Option<Box<generic_stack::Node<T>>>::Some(first);
            fact first.next == Option<Box<generic_stack::Node<T>>>::Some(second);
            fact first != 0;
        }
        impl<T> generic_stack::Stack<T> {
            fn size(&self) -> usize {
                views self.head;
                views self.len;
                owns pair: two_nodes<T>(self.head);
                requires pair.second != 0;
                ensures self.head == old(self.head);
                ensures (match self.head { Option::Some(p) => p.next, Option::None => self.head })
                    == old(match self.head { Option::Some(p) => p.next, Option::None => self.head });
                ensures same_allocation(pair.second, old(pair.second));
            }
        }
    "#;
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{error}"));
    let missing_field = source.replace("p.next", "p.missing");
    let error = ProgramVerificationSession::new_program_prepared(&missing_field, &prepared)
        .err()
        .expect("a named record has no arbitrary fields");
    assert!(
        error.to_string().contains("has no field `missing`"),
        "{error}"
    );
}

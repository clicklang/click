use super::*;

#[test]
fn mutex_automatic_frame_retirement_requires_destruction() {
    let function = program_function(
        ProgramType::Int32,
        "scope",
        vec![],
        program_return(crate::kernel::program_expression::int32_literal(0)),
    );
    for name in ["holder", "frame:holder", "lifetime:holder"] {
        let state = ExecutionState::new().with_local(name, int32(0));
        let address = state.locals.slot(name).unwrap().clone();
        let memory = SymbolicMemory::new().with_block(address.base.clone(), 40);
        let initialized =
            crate::kernel::mutexes::MutexContext::new(state.with_memory(memory.clone()))
                .initialize_empty(address.clone(), 40)
                .unwrap();
        assert!(matches!(
            end_function_body_automatic_lifetimes(
                initialized.state(),
                &function,
                &SymbolicMemory::new(),
                None
            ),
            Err(RuntimeError::MutexStorageScopeEnd { .. })
        ));
        // The caller's object remains live across a callee return.
        assert_eq!(
            end_function_body_automatic_lifetimes(initialized.state(), &function, &memory, None)
                .unwrap()
                .memory,
            memory
        );
        assert!(matches!(
            end_inline_frame_automatic_lifetimes(initialized.state(), &SymbolicMemory::new()),
            Err(RuntimeError::MutexStorageScopeEnd { .. })
        ));
        if name == "holder" {
            // The plain identity is the caller's object when the caller has it.
            assert_eq!(
                end_inline_frame_automatic_lifetimes(initialized.state(), &memory)
                    .unwrap()
                    .memory,
                memory
            );
        }
        let destroyed = initialized
            .destroy(&address, &PureFactContext::new())
            .unwrap();
        assert!(
            !end_function_body_automatic_lifetimes(
                destroyed.state(),
                &function,
                &SymbolicMemory::new(),
                None
            )
            .unwrap()
            .memory
            .has_block(&address.base)
        );
        assert!(
            !end_inline_frame_automatic_lifetimes(destroyed.state(), &SymbolicMemory::new())
                .unwrap()
                .memory
                .has_block(&address.base)
        );
    }
}

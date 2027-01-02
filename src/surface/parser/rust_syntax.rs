//! The Rust spelling of a sidecar: `fn` signatures, `impl` blocks, slices,
//! references, lifetimes and `as` casts, admitted when a `verifying` source
//! is Rust.

use super::*;

use crate::languages::rust::standard_library;

/// The importer name of the crate trait at `path` with type `arguments`:
/// `traits::Shape`, or `traits::Scale<i32>`.
fn trait_instance_name(path: &[String], arguments: &[String]) -> String {
    let mut name = crate::languages::rust::names::path_name(
        &path.iter().map(String::as_str).collect::<Vec<_>>(),
    );
    for argument in arguments {
        crate::languages::rust::names::push_type_argument(&mut name, argument);
    }
    name
}

/// The importer name of the type at `path` with type `arguments`:
/// `Option<u32>`, `Result<u32, u8>` and `Vec<u8>` as the library's types, at
/// their short or full paths, and any other as the path's instance,
/// `cells::Cell<i32>`.
pub(super) fn rust_type_instance_name(path: &[String], arguments: &[String]) -> String {
    use crate::languages::rust::names;
    let segments = path.iter().map(String::as_str).collect::<Vec<_>>();
    match arguments {
        [argument] if names::is_option_path(&segments) => names::option_type_name(argument),
        [ok, err] if names::is_result_path(&segments) => names::result_type_name(ok, err),
        [element] if let Some(path) = names::indexed_path(&segments) => path.instance(element),
        _ => trait_instance_name(path, arguments),
    }
}

fn selects_compound_literal(tokens: &[Token]) -> bool {
    matches!(tokens, [Token::Dot, Token::Ident(selector), Token::LParen, ..]
            if selector == "compound_literal")
}

/// A Rust sidecar's crate functions named as values, `Doubling(f)` with `f`
/// written `crate_name::twice`, as the address of the function the importer
/// names: `&` and the importer name, which reads as C's `&twice`. A path
/// names a function value only when the import has the function. Exclude
/// calls and item heads followed by `(`, type applications, path prefixes
/// and the named callee in `step(crate_name::twice, ...)`.
pub(super) fn rewrite_function_values<V>(
    tokens: Vec<Token>,
    positions: Vec<SourcePosition>,
    functions: &BTreeMap<String, V>,
) -> (Vec<Token>, Vec<SourcePosition>) {
    let mut out_tokens = Vec::with_capacity(tokens.len());
    let mut out_positions = Vec::with_capacity(positions.len());
    let mut index = 0;
    while index < tokens.len() {
        if let Some(Token::Ident(first)) = tokens.get(index)
            && tokens.get(index + 1) == Some(&Token::ColonColon)
            && !matches!(
                index.checked_sub(1).map(|at| &tokens[at]),
                Some(Token::ColonColon)
            )
        {
            let mut segments = vec![first.as_str()];
            let mut end = index + 1;
            while tokens.get(end) == Some(&Token::ColonColon)
                && let Some(Token::Ident(segment)) = tokens.get(end + 1)
            {
                segments.push(segment);
                end += 2;
            }
            let name = crate::languages::rust::names::path_name(&segments);
            let step_callee = matches!(&tokens[..index],
                [.., Token::Ident(step), Token::LParen] if step == "step");
            if !step_callee
                && !matches!(
                    tokens.get(end),
                    Some(Token::LParen | Token::LessThan | Token::ColonColon)
                )
                && !matches!(index.checked_sub(1).and_then(|at| tokens.get(at)), Some(Token::Ident(word)) if word == "verify")
                && !(tokens.get(end) == Some(&Token::Dot)
                    && matches!(index.checked_sub(1).and_then(|at| tokens.get(at)), Some(Token::Ident(word)) if word == "fn"))
                && functions.contains_key(&name)
            {
                // A compound literal names its owning function, even
                // when its crate and the source file have the same name.
                if !selects_compound_literal(&tokens[end..]) {
                    out_tokens.push(Token::Amp);
                    out_positions.push(positions[index].clone());
                }
                out_tokens.push(Token::Ident(name));
                out_positions.push(positions[index].clone());
                index = end;
                continue;
            }
        }
        out_tokens.push(tokens[index].clone());
        out_positions.push(positions[index].clone());
        index += 1;
    }
    (out_tokens, out_positions)
}

impl Parser {
    fn parse_rust_closure_contract_name(&mut self, owner: &str) -> Result<String, ClickError> {
        use crate::languages::rust::source_statements::{
            ClosureExpression, ClosureSite, closure_contract_name,
        };
        let mut statements = Vec::new();
        while self.chained_region_follows(&["statement"]) {
            self.expect(Token::Dot)?;
            self.expect_ident_spelling("statement")?;
            self.expect(Token::LParen)?;
            statements.push(self.expect_number("statement index")?);
            self.expect(Token::RParen)?;
        }
        self.expect(Token::Dot)?;
        let expression = if self.peek_ident() == Some("initializer") {
            self.position += 1;
            ClosureExpression::Initializer
        } else {
            self.expect_ident_spelling("call")?;
            self.expect(Token::LParen)?;
            let call = self.expect_number("call index")?;
            self.expect(Token::RParen)?;
            self.expect(Token::Dot)?;
            self.expect_ident_spelling("argument")?;
            self.expect(Token::LParen)?;
            let argument = self.expect_number("argument index")?;
            self.expect(Token::RParen)?;
            ClosureExpression::Argument { call, argument }
        };
        Ok(closure_contract_name(
            &ClosureSite {
                statements,
                expression,
            },
            owner,
        ))
    }

    /// Read a Rust signature, including a closure's written expression path.
    #[inline(never)]
    pub(super) fn parse_rust_function_signature(
        &mut self,
    ) -> Result<ParsedFunctionSignature, ClickError> {
        if !self.verifies_rust() {
            return Err(self.error(
                "a `fn` signature is the Rust spelling; a C or C++ source's contract is written `type name(type parameter, ...)`",
            ));
        }
        let written_instance = self.rust_written_instances.contains(&self.position);
        self.expect_ident_spelling("fn")?;
        let binding = self
            .current_reference_binding
            .as_ref()
            .map(ToString::to_string);
        // Generated coercion contracts have no written path. Their
        // receiver and trait carry the selected arguments instead.
        if let Some(crate::kernel::ReferenceBindingContract::Rust(contract)) =
            &self.current_reference_binding
        {
            let conversion = &contract.conversion;
            let (_, mut arguments) = rust_type_resources::split_type(&conversion.record);
            arguments.extend(rust_type_resources::split_type(&conversion.trait_name).1);
            self.bind_rust_instance_arguments(&arguments);
        }
        self.signature_name = self.here();
        let path = if binding.is_some() {
            Vec::new()
        } else {
            self.expect_rust_path("function name")?
        };
        self.rust_trait_type_parameters.clear();
        // A generic function's instance, written out at its types,
        // `fn cells::read<i32>(...)`, is named with them.
        let instance_arguments = self.rust_instance_arguments(written_instance);
        if !instance_arguments.is_empty() && !written_instance {
            return Err(self.error(
                "a generic function's instance has its generic function's contract at its \
                 types; write the contract once, on the generic function",
            ));
        }
        let callable_parameters = if instance_arguments.is_empty() {
            self.parse_rust_generic_parameters()?
        } else {
            BTreeMap::new()
        };
        let name = if let Some(binding) = binding {
            binding
        } else if self.rust_impl_type.is_some() || self.rust_trait_interface.is_some() {
            // A method's own name; an item inside it, `compute::LIMIT`,
            // follows as the importer writes path segments. A generic
            // method's written instance adds its type arguments below.
            crate::languages::rust::names::method_path_name(
                &path.iter().map(String::as_str).collect::<Vec<_>>(),
            )
        } else {
            trait_instance_name(&path, &instance_arguments)
        };
        let mut name = name;
        while self.chained_region_follows(&["statement"]) {
            name = self.parse_rust_closure_contract_name(&name)?;
        }
        self.expect(Token::LParen)?;
        let mut parameters = Vec::new();
        self.rust_signature_layout_names = Some(self.rust_layout_names.clone());
        // The importer encodes a method's receiver type and declaration path
        // in its identity. Its receiver is the first parameter, named `self`.
        let name = match self.rust_impl_type.clone() {
            // A trait interface does not know the receiver's concrete fields.
            // Declared object state is handled by `rewrite_trait_objects`.
            None if let Some(interface) = self.rust_trait_interface.clone() => {
                let Some(receiver) = self.parse_rust_receiver(None)? else {
                    return Err(
                        self.error("a trait method's interface takes `&self` or `&mut self`")
                    );
                };
                if !receiver.interface_type.is_pointer() {
                    return Err(
                        self.error("a trait method's interface takes `&self` or `&mut self`")
                    );
                }
                parameters.push(
                    self.parse_parameter_array_suffix("self".into(), receiver)?
                        .parameter,
                );
                if self.peek() == Some(&Token::Comma) {
                    self.position += 1;
                }
                let mut encoded = interface;
                crate::languages::rust::names::push_path_segment(&mut encoded, &name);
                encoded
            }
            Some(impl_type) => {
                if let Some(receiver) = self.parse_rust_receiver(Some(&impl_type))? {
                    let parsed = self.parse_parameter_array_suffix("self".into(), receiver)?;
                    parameters.push(parsed.parameter);
                    if self.peek() == Some(&Token::Comma) {
                        self.position += 1;
                    }
                }
                if self.rust_impl_destruct && name != "drop_glue" {
                    return Err(
                        self.error("an `impl Destruct` block declares `fn drop_glue(self)` for an owned value or `fn drop_glue(&mut self)` for a record with explicit memory")
                    );
                }
                match (&self.rust_impl_trait, &self.rust_impl_method_suffix) {
                    (None, _) if self.rust_impl_destruct => {
                        crate::languages::rust::names::RustDestructor::Glue(impl_type)
                            .contract_name()
                    }
                    (Some(trait_name), _) => crate::languages::rust::names::trait_method_name(
                        &impl_type, trait_name, &name,
                    ),
                    (None, Some(suffix)) => format!("{impl_type}_{name}_{suffix}"),
                    (None, None) => self.rust_inherent_method(
                        self.rust_impl_module.as_deref(),
                        &impl_type,
                        &name,
                        &instance_arguments,
                    )?,
                }
            }
            None => name,
        };
        self.check_rust_copy_bounds(&name)?;
        while self.peek() != Some(&Token::RParen) {
            let parameter_name = self.expect_ident("parameter name")?;
            self.expect(Token::Colon)?;
            let lifetime = usize::from(matches!(self.peek_next(), Some(Token::Lifetime(_))));
            let mutable = self.peek() == Some(&Token::Amp)
                && self.tokens.get(self.position + 1 + lifetime)
                    == Some(&Token::Ident("mut".into()));
            if let Some(slice_type) = self.take_rust_slice_value_type()? {
                // `bytes: &[T]` is one slice, as Rust passes it: its data
                // pointer and its length (`design/rust-slice-values.md`,
                // step 3b). The sidecar reads `bytes.len()`, `bytes[i]` and
                // `bytes.as_ptr()`.
                parameters.push(FunctionParameter::rust_slice(
                    parameter_name,
                    slice_type,
                    !mutable,
                ));
                if self.peek() != Some(&Token::Comma) {
                    break;
                }
                self.position += 1;
                continue;
            }
            let dyn_fn = self.peek() == Some(&Token::Amp)
                && matches!(self.tokens.get(self.position + 1), Some(Token::Ident(word)) if word == "dyn")
                && matches!(self.tokens.get(self.position + 2), Some(Token::Ident(word)) if word == "Fn");
            // `f: F` of a `<F: Fn(i32) -> i32>` parameter.
            if let Some(word) = self.peek_ident()
                && let Some(interface_type) = callable_parameters.get(word).cloned()
                && matches!(self.peek_next(), Some(Token::Comma | Token::RParen))
            {
                self.position += 1;
                parameters.push(FunctionParameter {
                    click_type: ClickType::Program(interface_type),
                    name: parameter_name,
                    constant: false,
                    pointee_constant: false,
                    reference: false,
                });
                if self.peek() != Some(&Token::Comma) {
                    break;
                }
                self.position += 1;
                continue;
            }
            let impl_fn = self.peek_ident() == Some("impl");
            if dyn_fn
                || impl_fn
                || (self.peek_ident() == Some("fn") && self.peek_next() == Some(&Token::LParen))
            {
                let interface_type = if dyn_fn {
                    self.parse_rust_dyn_fn_type()?
                } else if impl_fn {
                    self.parse_rust_impl_fn_type()?
                } else {
                    self.parse_rust_fn_pointer_type()?
                };
                parameters.push(FunctionParameter {
                    click_type: ClickType::Program(interface_type),
                    name: parameter_name,
                    constant: false,
                    pointee_constant: false,
                    reference: false,
                });
                if self.peek() != Some(&Token::Comma) {
                    break;
                }
                self.position += 1;
                continue;
            }
            let type_start = self.position;
            let parsed_type = self.parse_rust_type()?;
            self.record_rust_declared_value(&parameter_name, type_start);
            self.register_indexed_owner(parsed_type.interface_type);
            let parsed = self.parse_parameter_array_suffix(parameter_name, parsed_type)?;
            parameters.push(parsed.parameter);
            if self.peek() != Some(&Token::Comma) {
                break;
            }
            self.position += 1;
        }
        self.expect(Token::RParen)?;
        let returns_reference =
            self.peek() == Some(&Token::Arrow) && self.peek_next() == Some(&Token::Amp);
        let parsed_return_type = if self.peek() == Some(&Token::Arrow) {
            self.position += 1;
            // `-> &[T]` is one slice, as a slice parameter is
            // (`design/rust-slice-values.md`, step 3c): the contract reads
            // `result.len()`, `result[i]` and `result.as_ptr()`.
            if let Some(slice_type) = self.take_rust_slice_value_type()? {
                ParsedType {
                    interface_type: slice_type,
                    constant: false,
                    pointee_constant: false,
                    reference: false,
                }
            } else {
                let type_start = self.position;
                let product = self.peek() == Some(&Token::LParen)
                    && matches!(
                        self.rust_returned_loans
                            .get(&crate::languages::rust::names::split_type_arguments(&name).0),
                        Some(crate::languages::rust::LoanResult::Fields(_))
                    );
                let parsed = self.parse_rust_type_with_products(product)?;
                self.record_rust_declared_value("result", type_start);
                self.register_indexed_owner(parsed.interface_type);
                parsed
            }
        } else {
            ParsedType {
                interface_type: InterfaceType::Void,
                constant: false,
                pointee_constant: false,
                reference: false,
            }
        };
        // A box result, `-> Box<crate::S>`, is the struct's address.
        let return_type = match parsed_return_type.interface_type.struct_name() {
            Some(struct_name) => self.scalar_struct_value_type(struct_name)?,
            _ => parsed_return_type.interface_type,
        };
        let diverges = if self.peek_ident() == Some("diverges") {
            self.position += 1;
            true
        } else {
            false
        };
        self.record_abstract_pointer_params(&parameters);
        Ok(ParsedFunctionSignature {
            signature: FunctionSignature {
                c_source: None,
                origin: None,
                return_type,
                return_pointee_constant: false,
                return_reference: false,
                name,
                parameters,
                exceptional_type: None,
                diverges,
                declared_loadable_bytes: Vec::new(),
                rust_spelling: super::RustSignatureSpelling::rust(
                    self.rust_declared_values.clone(),
                    self.rust_signature_layout_names
                        .take()
                        .expect("Rust signature"),
                ),
            },
            reference_params: BTreeSet::new(),
            rust_reference_result: returns_reference.then_some(parsed_return_type),
        })
    }

    /// `impl Type { ... }` or `impl Trait for Type { ... }`: each `fn` inside
    /// is the method's contract and proof. A trait method is named by its
    /// type, as the imported function is.
    #[inline(never)]
    pub(super) fn parse_rust_impl_block(
        &mut self,
        function_blocks: &mut Vec<FunctionBlock>,
    ) -> Result<(), ClickError> {
        let written = self.rust_written_instances.contains(&self.position);
        self.expect_ident_spelling("impl")?;
        // A generic implementation, `impl<T> traits::Keep<T> for Echo`, is
        // verified once for every type: its type parameters are abstract
        // types in the block.
        let previous_copy = std::mem::take(&mut self.rust_copy_bounds);
        let generic = self.parse_rust_impl_parameters()?;
        let previous_abstract = std::mem::replace(
            &mut self.rust_abstract_type_parameters,
            generic.iter().cloned().collect(),
        );
        let result = self.parse_rust_impl_block_after_generics(function_blocks, written);
        self.rust_abstract_type_parameters = previous_abstract;
        self.rust_copy_bounds = previous_copy;
        result
    }

    /// `written` when the block is a generic struct's instance the token pass
    /// wrote out: its methods are `extern fn`s.
    fn parse_rust_impl_block_after_generics(
        &mut self,
        function_blocks: &mut Vec<FunctionBlock>,
        written: bool,
    ) -> Result<(), ClickError> {
        let mut impl_path = self.expect_rust_path("type name")?;
        // A crate trait's instance, `traits::Scale<i32>`, is named with its
        // type arguments; the standard library's operator traits take one.
        let instance = if impl_path.len() > 1 {
            self.parse_rust_type_arguments()?
        } else {
            Vec::new()
        };
        let suffix = self.parse_rust_trait_argument()?;
        let mut inherent = true;
        let mut destruct = false;
        // A crate trait is named by its path, as a crate type is; the
        // standard library's traits by their own names.
        let mut impl_trait = None;
        let mut for_instance = None;
        if self.peek_ident() == Some("for") {
            self.position += 1;
            destruct = impl_path == ["Destruct"];
            let drops = impl_path == ["Drop"];
            if suffix.is_none() && impl_path.len() > 1 {
                impl_trait = Some(trait_instance_name(&impl_path, &instance));
            }
            impl_path = self.expect_rust_path("type name")?;
            // The enum path pass has already joined an enum receiver's
            // segments into one name. Its arguments still follow the path.
            let for_arguments = self.parse_rust_type_arguments()?;
            if written {
                // Drop and Destruct bind their parameters on the receiver,
                // not on the trait. A caller can use a different binder.
                self.bind_rust_instance_arguments(&for_arguments);
            }
            // Rust itself writes `Drop` for every type of a generic one. An
            // instance has no body of its own to check a contract against.
            if !written
                && (destruct || drops)
                && !for_arguments
                    .iter()
                    .all(|argument| self.rust_abstract_type_parameters.contains(argument))
            {
                return Err(self.error(
                    "a generic type's destructor is written once, \
                     `impl<T> Drop for crate_name::Cell<T>`; an instance's destructor \
                     has that contract at its types",
                ));
            }
            if !for_arguments.is_empty() {
                for_instance = Some(trait_instance_name(&impl_path, &for_arguments));
            }
            inherent = false;
        } else if suffix.is_some() {
            return Err(self.error("a trait with a type argument is implemented `for` a type"));
        } else if !instance.is_empty()
            && !written
            && !instance
                .iter()
                .all(|argument| self.rust_abstract_type_parameters.contains(argument))
        {
            return Err(self.error(
                "a generic struct's methods are written once, `impl<T> crate_name::Cell<T>`; \
                 an instance's methods have their contracts at its types",
            ));
        }
        // A written instance at abstract types, from generic code, reads
        // them as abstract types.
        if written {
            self.bind_rust_instance_arguments(&instance);
        }
        self.expect(Token::LBrace)?;
        let segments: Vec<&str> = impl_path.iter().map(String::as_str).collect();
        // A generic struct's `impl` type is the instance it names,
        // `Cell<T>` or `Cell<i32>`.
        let impl_type = if inherent {
            trait_instance_name(&impl_path, &instance)
        } else if let Some(for_instance) = for_instance {
            for_instance
        } else {
            crate::languages::rust::names::path_name(&segments)
        };
        // An inherent block is taken to be in its type's module.
        let impl_module = (inherent && segments.len() > 1).then(|| {
            segments[..segments.len() - 1]
                .iter()
                .fold("__rust_q".to_string(), |encoded, segment| {
                    format!("{encoded}_I{}_{segment}", segment.len())
                })
        });
        let suffix = suffix.map(|(reference, mutable, name)| {
            let name = if name == "Self" {
                impl_type.clone()
            } else {
                name
            };
            let scalar = matches!(
                name.as_str(),
                "i32" | "u8" | "u16" | "u32" | "usize" | "bool"
            );
            match (reference, scalar) {
                (false, true) => name,
                (false, false) => format!("value_{}{name}", name.len()),
                (true, _) => format!("ref_{}{name}", if mutable { "mut_" } else { "" }),
            }
        });
        let previous = self.rust_impl_type.replace(impl_type);
        let previous_trait = std::mem::replace(&mut self.rust_impl_trait, impl_trait);
        let previous_destruct = std::mem::replace(&mut self.rust_impl_destruct, destruct);
        let previous_suffix = std::mem::replace(&mut self.rust_impl_method_suffix, suffix);
        let previous_module = std::mem::replace(&mut self.rust_impl_module, impl_module);
        let mut result = Ok(());
        while self.peek() != Some(&Token::RBrace) {
            let external =
                self.in_interface_file() || (written && self.peek_ident() == Some("extern"));
            if self.peek_ident() != Some("fn") && !external {
                result = Err(self.error("an `impl` block holds `fn` contracts"));
                break;
            }
            // The method's own name, which names its interface in the trait.
            let method = match self.tokens.get(self.position + 1 + usize::from(external)) {
                Some(Token::Ident(method)) => Some(method.clone()),
                _ => None,
            };
            // The clause proofs of a method written out at concrete types are
            // checked on the generic method.
            if written && external {
                self.rust_written_instances.insert(self.position);
            }
            match self.parse_function_block(external) {
                Ok(block) => {
                    if let (Some(trait_name), Some(method)) = (&self.rust_impl_trait, method)
                        && !self.rust_object_traits.contains(trait_name)
                    {
                        let mut interface = trait_name.clone();
                        crate::languages::rust::names::push_path_segment(&mut interface, &method);
                        self.rust_trait_implementations
                            .push((block.signature().name().to_string(), interface));
                    }
                    function_blocks.push(block)
                }
                Err(error) => {
                    result = Err(error);
                    break;
                }
            }
        }
        self.rust_impl_type = previous;
        self.rust_impl_trait = previous_trait;
        self.rust_impl_destruct = previous_destruct;
        self.rust_impl_method_suffix = previous_suffix;
        self.rust_impl_module = previous_module;
        result?;
        self.expect(Token::RBrace)?;
        Ok(())
    }

    /// A trait knows the type of each by-value argument and the result.
    /// Those can transfer their own resources. A receiver can supply
    /// only the abstract object handle, never its implementation's fields.
    fn trait_resource(&self, signature: &FunctionSignature, clause: &ResourceClause) -> bool {
        if let ResourceClause::Declared {
            access: ResourceAccessMode::Own,
            name,
            arguments,
            resource_arguments,
            resource_type_arguments,
            ..
        } = clause
            && resource_arguments.is_empty()
            && resource_type_arguments.is_empty()
            && let [argument] = arguments.as_slice()
        {
            use crate::kernel::BindingName;
            let value = match argument {
                SyntaxTerm::Binding(value)
                | SyntaxTerm::ProgramBinding(value)
                | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(BindingName::Named(
                    value,
                ))) => value.as_str(),
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    BindingName::ContractResult,
                )) => "result",
                _ => return false,
            };
            return value != "self"
                && signature
                    .rust_declared_values()
                    .get(value)
                    .is_some_and(|ty| ty.instance_name() == *name);
        }
        let Some(trait_name) = &self.rust_trait_interface else {
            return false;
        };
        let ResourceClause::Named { resource, .. } = clause else {
            return false;
        };
        matches!(resource.as_ref(), ResourceClause::Declared { name, .. }
            if *name == rust_trait_objects::object_family(trait_name))
    }

    /// `trait traits::Shape { ... }`: each `fn` inside is the interface of
    /// that method of the crate trait, whose contract every implementation
    /// must refine and a call through the trait assumes. A required method's
    /// is an external declaration; a default method's is written with the
    /// proof of its default body.
    #[inline(never)]
    pub(super) fn parse_rust_trait_block(
        &mut self,
        function_blocks: &mut Vec<FunctionBlock>,
    ) -> Result<(), ClickError> {
        self.expect_ident_spelling("trait")?;
        let path = self.expect_rust_path("trait name")?;
        if path.len() < 2 {
            return Err(self.error(
                "a crate trait is named by its path, as the crate writes it: `trait crate_name::Shape`",
            ));
        }
        let arguments = self.parse_rust_type_arguments()?;
        let interface = trait_instance_name(&path, &arguments);
        // A block naming the trait's type parameters is the generic block,
        // read once with each parameter an abstract type; one naming scalar
        // types is an instance's. The token pass has written each instance
        // out already.
        let scalars = arguments
            .iter()
            .filter(|argument| {
                super::rust_generic_traits::INSTANCE_SCALARS.contains(&argument.as_str())
            })
            .count();
        if scalars != 0 && scalars != arguments.len() {
            return Err(self.error(
                "a crate trait's `trait` block names its type parameters, `trait crate_name::Scale<T>`, or an instance's scalar types, `trait crate_name::Scale<i32>`",
            ));
        }
        let abstract_parameters = if scalars == 0 {
            arguments.iter().cloned().collect()
        } else {
            BTreeSet::new()
        };
        let previous_abstract =
            std::mem::replace(&mut self.rust_abstract_type_parameters, abstract_parameters);
        self.expect(Token::LBrace)?;
        let previous = self.rust_trait_interface.replace(interface);
        let mut result = Ok(());
        while self.peek() != Some(&Token::RBrace) {
            if self.peek_ident() != Some("fn") {
                result = Err(self.error("a `trait` block holds `fn` interfaces"));
                break;
            }
            // A default method's contract is proved of its body, as any
            // function's is, with a written proof or an omitted one. An
            // interface file only declares it.
            let external = self.in_interface_file()
                || !(self.rust_trait_method_has_proof() || self.rust_trait_method_has_body());
            match self.parse_function_block(external) {
                // Nor does it hold any of the receiver's resources.
                Ok(block)
                    if block.requires().iter().any(|requirement| {
                        matches!(requirement, Requirement::Resource(clause)
                            if !self.trait_resource(block.signature(), clause))
                    }) || block.ensures().iter().any(|clause| {
                        matches!(clause.ensure(), Ensure::Resource(resource)
                                if !self.trait_resource(block.signature(), resource))
                    }) =>
                {
                    result = Err(self.error(
                        "a trait method's interface holds no resources beyond its object state and the type resources of its by-value arguments and result",
                    ));
                    break;
                }
                Ok(block) => function_blocks.push(block),
                Err(error) => {
                    result = Err(error);
                    break;
                }
            }
        }
        self.rust_trait_interface = previous;
        self.rust_abstract_type_parameters = previous_abstract;
        result?;
        self.expect(Token::RBrace)?;
        Ok(())
    }

    /// A generic `impl` block's type parameters, `<T>` or `<T: Copy +
    /// Clone>`, by name; none when no `<` follows. A parameter's bounds are
    /// `Copy` and `Clone`, which a proof does not read.
    fn parse_rust_impl_parameters(&mut self) -> Result<Vec<String>, ClickError> {
        let mut parameters = Vec::new();
        if self.peek() != Some(&Token::LessThan) {
            return Ok(parameters);
        }
        self.position += 1;
        loop {
            let name = self.expect_ident("type parameter")?;
            if self.peek() == Some(&Token::Colon) {
                self.parse_rust_abstract_bounds(&name)?;
            }
            parameters.push(name);
            match self.peek() {
                Some(Token::Comma) => self.position += 1,
                _ => break,
            }
        }
        self.expect(Token::GreaterThan)?;
        Ok(parameters)
    }

    /// A generic crate trait's or a path's type arguments, `<i32>` or `<T,
    /// U>`, each a name; none when no `<` follows.
    pub(super) fn parse_rust_type_arguments(&mut self) -> Result<Vec<String>, ClickError> {
        let mut arguments = Vec::new();
        if self.peek() != Some(&Token::LessThan) {
            return Ok(arguments);
        }
        self.position += 1;
        loop {
            // A shared reference to a scalar, `&u8`: the item a slice
            // iterator yields, `Option<&u8>`.
            if self.peek() == Some(&Token::Amp) {
                self.position += 1;
                // A shared slice, `&[u8]`: the chunk a `chunks_exact`
                // iterator yields, `Option<&[u8]>`.
                if self.peek() == Some(&Token::LBracket) {
                    self.position += 1;
                    let element = self.expect_ident("type argument")?;
                    if rust_scalar_type(&element).is_none() {
                        return Err(self.error(
                            "a slice type argument is a shared slice of a scalar, `&[u8]`",
                        ));
                    }
                    self.expect(Token::RBracket)?;
                    arguments.push(format!("&[{element}]"));
                    match self.peek() {
                        Some(Token::Comma) => {
                            self.position += 1;
                            continue;
                        }
                        _ => break,
                    }
                }
                let mutable = self.peek_ident() == Some("mut");
                if mutable {
                    self.position += 1;
                }
                let (pointee, closed) = self.expect_rust_nested_type_name()?;
                arguments.push(format!("&{}{pointee}", if mutable { "mut " } else { "" }));
                if closed {
                    return Ok(arguments);
                }
            } else {
                let (argument, closed) = self.expect_rust_nested_type_name()?;
                arguments.push(argument);
                if closed {
                    return Ok(arguments);
                }
            }
            match self.peek() {
                Some(Token::Comma) => self.position += 1,
                _ => break,
            }
        }
        // `>>` closes this list and the one around it, `<S: traits::Scale<i32>>`.
        if self.peek() == Some(&Token::ShiftRight) {
            self.tokens[self.position] = Token::GreaterThan;
            return Ok(arguments);
        }
        self.expect(Token::GreaterThan)?;
        Ok(arguments)
    }

    /// Whether the method at `fn` is a default method, whose body the import
    /// holds under its interface's name.
    fn rust_trait_method_has_body(&self) -> bool {
        let (Some(interface), Some(Token::Ident(method))) = (
            &self.rust_trait_interface,
            self.tokens.get(self.position + 1),
        ) else {
            return false;
        };
        let mut name = interface.clone();
        crate::languages::rust::names::push_path_segment(&mut name, method);
        self.rust_bodies.contains(&name)
    }

    /// Whether the trait method at the parser's position is written with a
    /// proof, `fn twice(&self) -> i32 { ... } by { ... }`: the clause block,
    /// the first brace outside the signature's parentheses, is followed by
    /// `by`.
    fn rust_trait_method_has_proof(&self) -> bool {
        let mut parentheses = 0usize;
        let mut index = self.position;
        while let Some(token) = self.tokens.get(index) {
            match token {
                Token::LParen => parentheses += 1,
                Token::RParen => parentheses = parentheses.saturating_sub(1),
                Token::LBrace if parentheses == 0 => break,
                Token::Semicolon | Token::RBrace if parentheses == 0 => return false,
                _ => {}
            }
            index += 1;
        }
        let mut braces = 0usize;
        while let Some(token) = self.tokens.get(index) {
            match token {
                Token::LBrace => braces += 1,
                Token::RBrace => {
                    braces -= 1;
                    if braces == 0 {
                        return matches!(self.tokens.get(index + 1), Some(Token::Ident(word)) if word == "by");
                    }
                }
                _ => {}
            }
            index += 1;
        }
        false
    }

    /// The imported function an inherent method of a type named by a path
    /// is. The importer names it by the module its `impl` block is in,
    /// which Rust does not write, so the one imported function that is this
    /// method of this type is found by the rest of its name. Rust allows a
    /// type one inherent method of a name, so there is at most one. With
    /// no import to consult, or none found, the block is taken to be in its
    /// type's module.
    #[inline(never)]
    pub(super) fn rust_inherent_method(
        &self,
        module: Option<&str>,
        impl_type: &str,
        method: &str,
        arguments: &[String],
    ) -> Result<String, ClickError> {
        if module.is_some()
            && let Some(name) = self.rust_imported_inherent_method(impl_type, method, arguments)?
        {
            return Ok(name);
        }
        Ok(
            crate::languages::rust::names::inherent_method_instance_name(
                module, impl_type, method, arguments,
            ),
        )
    }

    /// The imported function that is inherent method `method` of the type
    /// named `impl_type`, at the method's own type `arguments`, whatever module its `impl` block is in; none when
    /// the import has no such method.
    fn rust_imported_inherent_method(
        &self,
        impl_type: &str,
        method: &str,
        arguments: &[String],
    ) -> Result<Option<String>, ClickError> {
        let suffix = crate::languages::rust::names::inherent_method_instance_name(
            Some(""),
            impl_type,
            method,
            arguments,
        );
        let methods = self.rust_inherent_methods.get_or_init(|| {
            let mut methods = BTreeMap::new();
            for name in self.locals_by_function.keys() {
                if let Some(suffix) = crate::languages::rust::names::impl_item_suffix(name) {
                    methods
                        .entry(suffix.to_owned())
                        .and_modify(|entry| *entry = None)
                        .or_insert_with(|| Some(name.clone()));
                }
            }
            methods
        });
        match methods.get(&suffix) {
            Some(Some(name)) => Ok(Some(name.clone())),
            Some(None) => Err(self.error(format!(
                "the import has more than one method `{method}` of this type"
            ))),
            None => Ok(None),
        }
    }

    /// A selector can name the method called by compiler-generated
    /// record glue. Resolve it from the same receiver as the call.
    fn rust_selected_method(
        &self,
        receiver: &str,
        method: &str,
    ) -> Result<Option<String>, ClickError> {
        if let Some(name) = self.rust_imported_inherent_method(receiver, method, &[])? {
            return Ok(Some(name));
        }
        Ok(self.rust_destructors.record_method(receiver, method))
    }

    /// Rust keeps modules and types in one namespace, so the path's
    /// parent names a type or a module, never both.
    fn rust_path_function(&self, path: &[String]) -> Result<String, ClickError> {
        // The enum path pass joins the receiver path before this
        // selector is read. Resolve it like an explicit type instance.
        if let [receiver, method] = path
            && self.rust_enum_types.contains_key(receiver)
        {
            return self.rust_inherent_method(None, receiver, method, &[]);
        }
        if let [parent @ .., _, method] = path
            && (!parent.is_empty() || self.struct_layouts.contains_key(&path[0]))
        {
            let impl_type = trait_instance_name(&path[..path.len() - 1], &[]);
            if let Some(name) = self.rust_selected_method(&impl_type, method)? {
                return Ok(name);
            }
        }
        Ok(trait_instance_name(path, &[]))
    }

    /// A source-qualified binding can name a materialized value in a
    /// crate function. Only consume the Rust path before the literal
    /// selector, leaving constructors and ordinary calls to their parser.
    pub(super) fn rust_literal_owner(&self) -> bool {
        if !self.verifies_rust() || self.peek() != Some(&Token::ColonColon) {
            return false;
        }
        let mut rest = &self.tokens[self.position..];
        while let [Token::ColonColon, Token::Ident(_), tail @ ..] = rest {
            rest = tail;
        }
        selects_compound_literal(rest)
    }

    /// A Rust path, `name` or `crate_name::module::name`, as its segments.
    #[inline(never)]
    pub(super) fn expect_rust_path(&mut self, what: &str) -> Result<Vec<String>, ClickError> {
        let mut segments = vec![self.expect_ident(what)?];
        while self.peek() == Some(&Token::ColonColon) {
            self.position += 1;
            segments.push(self.expect_ident(what)?);
        }
        Ok(segments)
    }

    /// A Rust path as the name the importer gives the item it names.
    #[inline(never)]
    pub(super) fn expect_rust_path_name(&mut self, what: &str) -> Result<String, ClickError> {
        let path = self.expect_rust_path(what)?;
        Ok(crate::languages::rust::names::path_name(
            &path.iter().map(String::as_str).collect::<Vec<_>>(),
        ))
    }

    /// A type's path and any type arguments, as the importer names an
    /// instance of a generic struct: `cells::Cell<T>` or `cells::Cell<i32>`.
    fn expect_rust_type_name(&mut self, what: &str) -> Result<String, ClickError> {
        let path = self.expect_rust_path(what)?;
        let arguments = if rust_scalar_type(&path.join("::")).is_none() {
            self.parse_rust_type_arguments()?
        } else {
            Vec::new()
        };
        Ok(self.rust_spelled_instance(&path, &arguments))
    }

    /// A type argument as a diagnostic prints it, `u32`, `box_fields::Cell`
    /// or `Box<box_fields::Cell>`, as the importer names the type: its path
    /// and its own type arguments, nested to any depth.
    /// Also whether its own list ended in `>>`, which closes the list around
    /// it too.
    fn expect_rust_nested_type_name(&mut self) -> Result<(String, bool), ClickError> {
        if self.peek() == Some(&Token::Amp) {
            self.position += 1;
            let mutable = self.peek_ident() == Some("mut");
            if mutable {
                self.position += 1;
            }
            if self.peek() == Some(&Token::Amp) {
                return Err(self.error("nested reference type argument"));
            }
            let (pointee, closed) = self.expect_rust_nested_type_name()?;
            return Ok((
                format!("&{}{pointee}", if mutable { "mut " } else { "" }),
                closed,
            ));
        }
        let at = self.error_context();
        let path = self.expect_rust_path("type argument")?;
        let mut arguments = Vec::new();
        let mut closes_enclosing = false;
        if self.peek() == Some(&Token::LessThan) {
            self.position += 1;
            (arguments, closes_enclosing) = self.rust_nested_type_arguments()?;
        } else if self.rust_signature_layout_names.is_some()
            && let [name] = path.as_slice()
            && !self.rust_abstract_type_parameters.contains(name)
            && rust_type_resources::parameter_leaf(
                name,
                &self.struct_layouts,
                &self.rust_enum_types,
            )
        {
            // A layout selected for another signature may mention this
            // name. Only the current signature can put it in scope.
            return Err(self
                .error_at(at, format!("undeclared Rust type parameter `{name}`"))
                .with_kind(ClickErrorKind::Type));
        }
        Ok((
            self.rust_spelled_instance(&path, &arguments),
            closes_enclosing,
        ))
    }

    /// Pointer layouts erase ownership. Retain the type actually used in
    /// this signature, including nested arguments, for expansion and replay.
    fn rust_spelled_instance(&mut self, path: &[String], arguments: &[String]) -> String {
        let name = rust_type_instance_name(path, arguments);
        if let Some(layouts) = &mut self.rust_signature_layout_names
            && let Some(ty) = self.rust_enum_types.get(&name)
        {
            let key = ty.term_name();
            if layouts.get(key) != Some(&name) {
                layouts.insert(key, name.clone());
            }
        }
        name
    }

    /// The type arguments after a list's `<`, each as
    /// [`Self::expect_rust_nested_type_name`] reads it, with the closing `>`.
    /// A `>>` closes this list and the one around it: it is consumed here and
    /// reported, never rewritten, so a speculative parse that backtracks over
    /// it reads it the same way again.
    fn rust_nested_type_arguments(&mut self) -> Result<(Vec<String>, bool), ClickError> {
        let mut arguments = Vec::new();
        loop {
            let (argument, closed) = self.expect_rust_nested_type_name()?;
            arguments.push(argument);
            if closed {
                return Ok((arguments, false));
            }
            if self.peek() != Some(&Token::Comma) {
                break;
            }
            self.position += 1;
        }
        let closes_enclosing = match self.peek() {
            Some(Token::GreaterThan) => false,
            Some(Token::ShiftRight) => true,
            _ => return Err(self.error("expected `,` or `>` after a type argument")),
        };
        self.position += 1;
        Ok((arguments, closes_enclosing))
    }

    /// The function a `call(f, j)` selector names, after its first segment
    /// `first`, written as a diagnostic prints it: a path, `str::as_bytes`,
    /// with any type arguments, `Box::drop<box_fields::Cell>` or
    /// `cells::read::<i32>`, or a method of a generic type's instance,
    /// `cells::Cell<i32>::get`. Returns the importer's name for it, which is
    /// the call's target.
    pub(super) fn rust_call_selector_function(
        &mut self,
        first: String,
    ) -> Result<String, ClickError> {
        // A library path, `str::as_bytes`, arrives as one resolved name.
        let mut path = first.split("::").map(str::to_owned).collect::<Vec<_>>();
        loop {
            if self.peek() == Some(&Token::ColonColon) && self.peek_next() == Some(&Token::LessThan)
            {
                self.position += 1;
            }
            if self.peek() == Some(&Token::LessThan) {
                self.position += 1;
                let (arguments, closes_enclosing) = self.rust_nested_type_arguments()?;
                if closes_enclosing {
                    return Err(self.error("unmatched `>` after type arguments"));
                }
                if self.peek() != Some(&Token::ColonColon) {
                    return Ok(trait_instance_name(&path, &arguments));
                }
                self.position += 1;
                let method = self.expect_ident("method name")?;
                let impl_type = rust_type_instance_name(&path, &arguments);
                if let Some(name) = self.rust_selected_method(&impl_type, &method)? {
                    return Ok(name);
                }
                let module = (path.len() > 1).then(|| {
                    crate::languages::rust::names::qualified_name(
                        path[..path.len() - 1].iter().map(String::as_str),
                    )
                });
                return Ok(crate::languages::rust::names::inherent_method_name(
                    module.as_deref(),
                    &impl_type,
                    &method,
                ));
            }
            if self.peek() != Some(&Token::ColonColon) {
                return self.rust_path_function(&path);
            }
            self.position += 1;
            path.push(self.expect_ident("called function")?);
        }
    }

    /// The scalar type arguments after a function's name, `<i32>`, that
    /// name a generic function's instance, with the list consumed; none,
    /// with nothing consumed, otherwise.
    ///
    /// A `written` instance may be at abstract types too, `fn
    /// cells::read<T>(...)` called from generic code: those are abstract
    /// type parameters in its signature.
    fn rust_instance_arguments(&mut self, written: bool) -> Vec<String> {
        if self.peek() != Some(&Token::LessThan) {
            return Vec::new();
        }
        let mut arguments = Vec::new();
        let mut index = self.position + 1;
        loop {
            match self.tokens.get(index) {
                Some(Token::Ident(argument))
                    if written
                        || rust_generic_traits::INSTANCE_SCALARS.contains(&argument.as_str()) =>
                {
                    arguments.push(argument.clone());
                }
                _ => return Vec::new(),
            }
            match self.tokens.get(index + 1) {
                Some(Token::Comma) => index += 2,
                Some(Token::GreaterThan) => break,
                _ => return Vec::new(),
            }
        }
        self.position = index + 2;
        self.bind_rust_instance_arguments(&arguments);
        arguments
    }

    fn bind_rust_instance_arguments(&mut self, arguments: &[String]) {
        rust_type_resources::bind_instance_arguments(
            &mut self.rust_abstract_type_parameters,
            arguments,
            &self.struct_layouts,
            &self.rust_enum_types,
        );
    }

    /// A lifetime, `'a` in `&'a T`, which a contract does not use.
    pub(super) fn skip_rust_lifetime(&mut self) {
        if matches!(self.peek(), Some(Token::Lifetime(_))) {
            self.position += 1;
        }
    }

    /// A call step's Rust callee after its first segment `first`: the rest
    /// of its path and type arguments. A receiver's type arguments precede
    /// the final method name, as in `crate_name::Stack::<u32>::push`.
    pub(super) fn rust_step_callee(
        &mut self,
        first: String,
    ) -> Result<(String, Option<String>), ClickError> {
        let mut path = vec![first];
        while self.peek() == Some(&Token::ColonColon) && self.peek_next() != Some(&Token::LessThan)
        {
            self.position += 1;
            path.push(self.expect_ident("function name")?);
        }
        if self.peek() == Some(&Token::ColonColon) {
            self.position += 1;
        }
        let arguments = self.rust_instance_arguments(true);
        if !arguments.is_empty() && self.peek() == Some(&Token::ColonColon) {
            self.position += 1;
            let method = self.expect_ident("method name")?;
            let impl_type = trait_instance_name(&path, &arguments);
            let module = (path.len() > 1).then(|| {
                crate::languages::rust::names::qualified_name(
                    path[..path.len() - 1].iter().map(String::as_str),
                )
            });
            let callee = self.rust_inherent_method(module.as_deref(), &impl_type, &method, &[])?;
            let written = format!("{}::<{}>::{method}", path.join("::"), arguments.join(", "));
            return Ok((callee, Some(written)));
        }
        let callee = if arguments.is_empty() {
            self.rust_path_function(&path)?
        } else {
            trait_instance_name(&path, &arguments)
        };
        let written = if !arguments.is_empty() {
            Some(format!("{}<{}>", path.join("::"), arguments.join(", ")))
        } else {
            (path.len() > 1).then(|| path.join("::"))
        };
        Ok((callee, written))
    }

    /// An abstract type parameter's bounds after its name, `: Copy + Clone`.
    fn parse_rust_abstract_bounds(&mut self, parameter: &str) -> Result<(), ClickError> {
        self.expect(Token::Colon)?;
        loop {
            match self.peek_ident() {
                Some("Copy") => {
                    self.rust_copy_bounds.insert(parameter.to_string());
                }
                Some("Clone") => {}
                _ => {
                    return Err(
                        self.error("an abstract type parameter's bounds are `Copy` and `Clone`")
                    );
                }
            }
            self.position += 1;
            if self.peek() != Some(&Token::Plus) {
                return Ok(());
            }
            self.position += 1;
        }
    }

    /// Refuses a `Copy` bound the head of the imported function `name`
    /// writes and its Rust source does not: a value of a `Copy` parameter
    /// owns nothing, so a contract could give a caller what no value holds.
    fn check_rust_copy_bounds(&self, name: &str) -> Result<(), ClickError> {
        if let Some(copy) = self.rust_copy_parameters.get(name)
            && let Some(parameter) = self.rust_copy_bounds.difference(copy).next()
        {
            let parameter = crate::languages::rust::names::scoped_parameter_source(parameter)
                .unwrap_or(parameter);
            return Err(self.error(rust_type_resources::missing_copy_bound(name, parameter)));
        }
        Ok(())
    }

    /// The generic parameters after a function's name: lifetimes, `<'a, 'b:
    /// 'a>`, which a contract does not use, and callable type parameters,
    /// `<F: Fn(i32) -> i32>`, by name. The importer refuses other generic
    /// functions, so other type parameters are refused here too.
    pub(super) fn parse_rust_generic_parameters(
        &mut self,
    ) -> Result<BTreeMap<String, InterfaceType>, ClickError> {
        let mut callable = BTreeMap::new();
        if self.peek() != Some(&Token::LessThan) {
            return Ok(callable);
        }
        self.position += 1;
        loop {
            // A type parameter bound by nothing a proof reads, `T` or `T:
            // Copy`, is an abstract type: the function is verified once for
            // every type.
            if let Some(word) = self.peek_ident()
                && word != "Fn"
                && (matches!(self.peek_next(), Some(Token::Comma | Token::GreaterThan))
                    || self.peek_next() == Some(&Token::Colon)
                        && matches!(
                            self.tokens.get(self.position + 2),
                            Some(Token::Ident(bound)) if bound == "Copy" || bound == "Clone"
                        ))
            {
                let name = word.to_string();
                self.position += 1;
                if self.peek() == Some(&Token::Colon) {
                    self.parse_rust_abstract_bounds(&name)?;
                }
                if callable.contains_key(&name)
                    || self.rust_trait_type_parameters.contains(&name)
                    || !self.rust_abstract_type_parameters.insert(name)
                {
                    return Err(self.error("a type parameter is declared twice"));
                }
                if self.peek() == Some(&Token::Comma) {
                    self.position += 1;
                }
                if self.peek() == Some(&Token::GreaterThan) {
                    self.position += 1;
                    return Ok(callable);
                }
                continue;
            }
            if let Some(word) = self.peek_ident()
                && self.peek_next() == Some(&Token::Colon)
            {
                let name = word.to_string();
                self.position += 2;
                // `T: traits::Shape`: a crate trait, named by its path.
                if self.peek_ident() != Some("Fn") && self.peek_next() == Some(&Token::ColonColon) {
                    self.expect_rust_path("trait name")?;
                    self.parse_rust_type_arguments()?;
                    if callable.contains_key(&name) || !self.rust_trait_type_parameters.insert(name)
                    {
                        return Err(self.error("a type parameter is declared twice"));
                    }
                    if self.peek() == Some(&Token::Comma) {
                        self.position += 1;
                    }
                    if self.peek() == Some(&Token::GreaterThan) {
                        self.position += 1;
                        return Ok(callable);
                    }
                    continue;
                }
                if self.peek_ident() != Some("Fn") {
                    return Err(self.error(
                        "a `fn` signature's type parameter is supported only with an `Fn(...) -> ...` bound or a crate trait's, such as `<T: crate_name::Shape>`",
                    ));
                }
                self.position += 1;
                let signature = self.parse_rust_callable_signature()?;
                if callable.insert(name, signature).is_some() {
                    return Err(self.error("a type parameter is declared twice"));
                }
                if self.peek() == Some(&Token::Comma) {
                    self.position += 1;
                }
                if self.peek() == Some(&Token::GreaterThan) {
                    self.position += 1;
                    return Ok(callable);
                }
                continue;
            }
            let Some(Token::Lifetime(_)) = self.peek() else {
                return Err(self.error(
                    "a `fn` signature's generic parameters may only be lifetimes, such as `<'a>`, and `Fn` type parameters, such as `<F: Fn(i32) -> i32>`",
                ));
            };
            self.position += 1;
            if self.peek() == Some(&Token::Colon) {
                self.position += 1;
                while matches!(self.peek(), Some(Token::Lifetime(_))) {
                    self.position += 1;
                    if self.peek() != Some(&Token::Plus) {
                        break;
                    }
                    self.position += 1;
                }
            }
            if self.peek() == Some(&Token::Comma) {
                self.position += 1;
            }
            if self.peek() == Some(&Token::GreaterThan) {
                self.position += 1;
                return Ok(callable);
            }
        }
    }

    /// The type argument of an operator trait, `<u32>`, `<&Lanes>` or
    /// `<Self>`: whether it is a reference, whether that is mutable, and
    /// the type's name. The caller turns it into the suffix the Rust
    /// importer gives the implementation's methods (`rhs_name` in
    /// `src/languages/rust/charon/assignment_operators.rs`): a scalar by its
    /// name, a record by value as `value_<length><name>`, and a reference as
    /// `ref_` or `ref_mut_` and what it refers to. `None`, with nothing
    /// consumed, for a trait without one.
    #[inline(never)]
    pub(super) fn parse_rust_trait_argument(
        &mut self,
    ) -> Result<Option<(bool, bool, String)>, ClickError> {
        if self.peek() != Some(&Token::LessThan) {
            return Ok(None);
        }
        self.position += 1;
        let reference = self.peek() == Some(&Token::Amp);
        if reference {
            self.position += 1;
            self.skip_rust_lifetime();
        }
        let mutable = reference && self.peek_ident() == Some("mut");
        if mutable {
            self.position += 1;
        }
        let name = self.expect_rust_path_name("type name")?;
        self.expect(Token::GreaterThan)?;
        Ok(Some((reference, mutable, name)))
    }

    /// A method's receiver: `&self`, `&mut self` or `self`, as the type of
    /// the parameter it is. `None`, with nothing consumed, for an associated
    /// function that takes no receiver.
    pub(super) fn parse_rust_receiver(
        &mut self,
        impl_type: Option<&str>,
    ) -> Result<Option<ParsedType>, ClickError> {
        let start = self.position;
        let reference = self.peek() == Some(&Token::Amp);
        if reference {
            self.position += 1;
            self.skip_rust_lifetime();
        }
        let mutable = reference && self.peek_ident() == Some("mut");
        if mutable {
            self.position += 1;
        }
        if self.peek_ident() != Some("self") {
            self.position = start;
            return Ok(None);
        }
        self.position += 1;
        let receiver = impl_type.map_or(InterfaceType::Opaque, |name| {
            self.rust_enum_types.get(name).copied().map_or_else(
                || InterfaceType::struct_type(name),
                InterfaceType::Parameter,
            )
        });
        Ok(Some(ParsedType {
            interface_type: if reference { receiver.ptr() } else { receiver },
            constant: false,
            pointee_constant: reference && !mutable,
            reference: false,
        }))
    }

    /// Read a single wide reference in a signature, binder or type argument.
    /// Leave a reference to a fixed array for the ordinary reference parser.
    #[inline(never)]
    pub(super) fn take_rust_slice_value_type(
        &mut self,
    ) -> Result<Option<InterfaceType>, ClickError> {
        if !self.verifies_rust() || self.peek() != Some(&Token::Amp) {
            return Ok(None);
        }
        let lifetime = usize::from(matches!(self.peek_next(), Some(Token::Lifetime(_))));
        let mutable =
            self.tokens.get(self.position + 1 + lifetime) == Some(&Token::Ident("mut".into()));
        let bracket = self.position + 1 + lifetime + usize::from(mutable);
        if !mutable && self.tokens.get(bracket) == Some(&Token::Ident("str".into())) {
            self.position = bracket + 1;
            self.implied_library_modules.insert(super::SLICE_MODULE);
            self.implied_library_modules.insert(super::STR_MODULE);
            return Ok(Some(InterfaceType::Str.ptr()));
        }
        if self.tokens.get(bracket) != Some(&Token::LBracket)
            || self.tokens.get(bracket + 2) == Some(&Token::Semicolon)
        {
            return Ok(None);
        }
        self.position = bracket + 1;
        let spelling = self.expect_rust_type_name("slice element type")?;
        let Some(element) = rust_scalar_type(&spelling) else {
            // A generic slice crosses a boundary as the imported loan
            // handle, including when it is a component of a split pair.
            let constructor = crate::languages::rust::names::slice_handle(mutable);
            let mut handle = String::from(constructor);
            crate::languages::rust::names::push_type_argument(&mut handle, &spelling);
            if let Some(ty) = self.rust_enum_types.get(&handle).copied() {
                self.expect(Token::RBracket)?;
                self.implied_library_modules.insert(
                    standard_library::handle_owner(constructor)
                        .expect("library slice handle")
                        .module,
                );
                return Ok(Some(InterfaceType::Parameter(ty)));
            }
            return Err(self.error(format!(
                "a slice of `{spelling}` in a `fn` signature is not supported; the Rust importer reads slices of scalars only"
            )));
        };
        self.expect(Token::RBracket)?;
        self.implied_library_modules.insert(super::SLICE_MODULE);
        Ok(Some(element.slice().ptr()))
    }

    fn rust_owned_cell_of(&mut self, term: &SyntaxTerm) -> Result<SyntaxTerm, ClickError> {
        match term {
            SyntaxTerm::Old(inner) => Ok(SyntaxTerm::Old(Box::new(self.rust_load_of(inner)?))),
            SyntaxTerm::At {
                selector,
                expression,
            } => Ok(SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(self.rust_load_of(expression)?),
            }),
            _ if super::rust_reference_authority::parameter_name(term).is_some_and(|name| {
                !self
                    .quantifier_binders
                    .iter()
                    .any(|bound| bound.written() == Some(name))
            }) =>
            {
                Ok(SyntaxTerm::Old(Box::new(self.rust_load_of(term)?)))
            }
            _ => self.rust_load_of(term),
        }
    }

    /// `*term` as the parser reads `*` on it: a struct's value is its
    /// fields' values, any other value the cell's contents.
    pub(super) fn rust_load_of(&mut self, term: &SyntaxTerm) -> Result<SyntaxTerm, ClickError> {
        if let Some(struct_name) = self.contract_expression_struct_name(term)
            && self.struct_layouts.contains_key(struct_name)
        {
            return self.struct_value_expression(term.clone(), struct_name);
        }
        let Some(pointer) =
            crate::surface::lowering::contract_expression_as_program_expression(term)
        else {
            return Err(self.error(
                "the value this type owns through itself is read through a current C fragment only",
            ));
        };
        Ok(crate::surface::lowering::contract_c_unary(
            term.clone(),
            ProgramExpression::Load(Box::new(pointer)),
        ))
    }

    /// `left == right` (or `!=`) on two values of one Rust type: where the
    /// type owns a cell through itself, `owns *self`, the values are equal
    /// when their direct parts are and their cells' values are, each read in
    /// its side's state (`design/abstract-types.md`). Any other comparison
    /// is the one written.
    pub(super) fn rust_value_comparison(
        &mut self,
        left: SyntaxTerm,
        operator: ComparisonOperator,
        right: SyntaxTerm,
    ) -> Result<SyntaxProposition, ClickError> {
        if !matches!(
            operator,
            ComparisonOperator::Equal | ComparisonOperator::NotEqual
        ) {
            return Ok(self.specification_comparison(left, operator, right));
        }
        let mut cells = Vec::new();
        if let Some(declared) = rust_reference_authority::declared_owning_comparison(
            &left,
            &right,
            &self.rust_declared_values,
        ) {
            cells.push((declared, left.clone(), right.clone()));
        } else {
            self.rust_record_cells(&left, &right, &mut cells);
        }
        if cells.is_empty() {
            return Ok(self.specification_comparison(left, operator, right));
        }
        let mut parts = vec![self.specification_comparison(left, ComparisonOperator::Equal, right)];
        // A value includes each cell owned through itself, in the state of
        // that operand. The field's declared type determines the same chain
        // as the declaration of a standalone value of the type.
        for (mut declared, mut left, mut right) in cells {
            while let Some(ty) = declared.owned_cell() {
                left = self.rust_owned_cell_of(&left)?;
                right = self.rust_owned_cell_of(&right)?;
                let cell = self.specification_comparison(
                    left.clone(),
                    ComparisonOperator::Equal,
                    right.clone(),
                );
                parts.push(cell);
                let Some(inner) = ty else { break };
                declared = inner;
            }
        }
        // Keep each nested owner's equality together. The printer can
        // then name the whole value, or its direct part with a cast.
        let equal = parts
            .into_iter()
            .rev()
            .reduce(|rest, part| SyntaxProposition::And(Box::new(part), Box::new(rest)))
            .expect("the direct comparison");
        Ok(match operator {
            ComparisonOperator::NotEqual => SyntaxProposition::Not(Box::new(equal)),
            _ => equal,
        })
    }

    /// A whole by-value record is already a constructor over its direct
    /// fields. Compare the owned parts of those fields too, using the same
    /// substituted field types that transfer their ownership.
    fn rust_record_cells(
        &self,
        left: &SyntaxTerm,
        right: &SyntaxTerm,
        cells: &mut Vec<(DeclaredRustType, SyntaxTerm, SyntaxTerm)>,
    ) {
        fn parts(value: &SyntaxTerm) -> Option<(&AlgebraicTypeApplication, &[SyntaxTerm])> {
            let inner = match value {
                SyntaxTerm::Old(inner)
                | SyntaxTerm::At {
                    expression: inner, ..
                } => inner.as_ref(),
                _ => value,
            };
            let SyntaxTerm::AlgebraicConstructor {
                algebraic_type,
                arguments,
                ..
            } = inner
            else {
                return None;
            };
            Some((algebraic_type, arguments))
        }
        let (Some((name, lhs)), Some((other, rhs))) = (parts(left), parts(right)) else {
            return;
        };
        if name != other {
            return;
        }
        let (name, fields) = if let Some(record) =
            crate::surface::struct_values::record_name(&name.name)
            && let Some(value) = self
                .struct_value_types
                .get(&name.name)
                .and_then(|ty| ty.struct_value())
        {
            (record, value.fields())
        } else if let Some(&Some(carrier)) = self.rust_load_types.get(name)
            && let Some(record) = self.rust_layout_names.get(carrier.term_name())
            && let Some(product) = self
                .struct_layouts
                .get(record)
                .and_then(|layout| layout.product())
        {
            (record.as_str(), product.fields.as_ref())
        } else {
            return;
        };
        let field_at = |record: &SyntaxTerm, field: &SyntaxTerm| match record {
            SyntaxTerm::Old(_) => SyntaxTerm::Old(Box::new(field.clone())),
            SyntaxTerm::At { selector, .. } => SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(field.clone()),
            },
            _ => field.clone(),
        };
        let layout = &self.struct_layouts[name];
        for ((field, a), b) in fields.iter().zip(lhs).zip(rhs) {
            let Some(ty) = layout.field(field).and_then(|field| field.rust_type()) else {
                continue;
            };
            let declared = DeclaredRustType::of_instance(ty);
            if declared.owns_its_cell() {
                cells.push((declared, field_at(left, a), field_at(right, b)));
            }
        }
    }

    /// Record the Rust type the tokens from `start` to here spell as the
    /// declared type of the value `name`.
    pub(super) fn record_rust_declared_value(&mut self, name: &str, start: usize) {
        if let Some(declared) = super::rust_reference_authority::DeclaredRustType::of_tokens(
            &self.tokens[start..self.position],
        ) {
            self.rust_declared_values.insert(name.to_string(), declared);
        }
    }

    /// Signature types imply their library even when the proof uses no
    /// shorthand. A local declaration can introduce another indexed type.
    fn register_indexed_owner(
        &mut self,
        ty: InterfaceType,
    ) -> Option<(bool, standard_library::IndexedOwner)> {
        let reference = ty.is_thin_pointer();
        let InterfaceType::Parameter(value_type) = ty.pointee().unwrap_or(ty) else {
            return None;
        };
        let owner = standard_library::indexed_owner(value_type.primitive_instance()?.name())?;
        self.implied_library_modules.insert(owner.module);
        Some((reference, owner))
    }

    /// Use the declaration in scope at the read, including a local that
    /// shadows a parameter. The indexed owner supplies both projections.
    pub(super) fn take_rust_indexed_method(
        &mut self,
        name: &str,
    ) -> Result<Option<SyntaxTerm>, ClickError> {
        if !self.verifies_rust() || !matches!(self.peek(), Some(Token::Dot | Token::LBracket)) {
            return Ok(None);
        }
        let Some((reference, owner)) = self
            .named_operand_type(name)
            .and_then(|ty| self.register_indexed_owner(ty))
        else {
            return Ok(None);
        };
        let receiver = if reference {
            SyntaxTerm::ProgramExpression(ProgramExpression::Load(Box::new(
                ProgramExpression::Variable(name.into()),
            )))
        } else {
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable((name.to_string()).into()))
        };
        if self.peek() == Some(&Token::Dot)
            && self.peek_next() == Some(&Token::Ident("len".into()))
            && self.tokens.get(self.position + 2) == Some(&Token::LParen)
            && self.tokens.get(self.position + 3) == Some(&Token::RParen)
        {
            self.position += 4;
            return Ok(Some(SyntaxTerm::Call {
                name: owner.length.to_string(),
                arguments: vec![receiver].into(),
            }));
        }
        if self.peek() == Some(&Token::LBracket) {
            self.position += 1;
            let index = self.parse_contract_expression()?;
            self.expect(Token::RBracket)?;
            return Ok(Some(SyntaxTerm::Call {
                name: owner.element.to_string(),
                arguments: vec![receiver, index].into(),
            }));
        }
        Ok(None)
    }

    /// `iter.<accessor>`, Rust's own accessors of a loop's iterator
    /// (`iter.len()`, `iter.as_slice()`, a range's `iter.start`): inside a
    /// `loop` block, read from the iterator that loop advances, which the
    /// loop phase binds; with `loop_index`, `loop(i).iter`, that loop's,
    /// read here. The cursor sits after `iter`. `iter.as_slice()` reads as a
    /// slice parameter does, its data: `iter.as_slice().len()` is
    /// `iter.len()`.
    pub(super) fn take_rust_iterator_method(
        &mut self,
        name: &str,
        loop_index: Option<usize>,
    ) -> Result<Option<SyntaxTerm>, ClickError> {
        if !self.verifies_rust() || name != "iter" {
            return Ok(None);
        }
        let accessor_at = |parser: &Self, at: usize| -> Option<(String, usize)> {
            let Some(Token::Dot) = parser.tokens.get(at) else {
                return None;
            };
            let Some(Token::Ident(name)) = parser.tokens.get(at + 1) else {
                return None;
            };
            let call = parser.tokens.get(at + 2) == Some(&Token::LParen)
                && parser.tokens.get(at + 3) == Some(&Token::RParen);
            Some(if call {
                (format!("{name}()"), 4)
            } else {
                (name.clone(), 2)
            })
        };
        let at = self.position;
        let accessor = accessor_at(self, at).map(|(accessor, width)| {
            // `iter.as_slice().len()` is `iter.len()`, its data pointer is
            // `iter.as_slice().as_ptr()`, and a slice field's length and
            // data pointer are `iter.v.len()` and `iter.v.as_ptr()`. An
            // index `iter.as_slice()[i]` or `iter.v[i]` reads through the
            // data pointer, as a slice parameter's does.
            match accessor_at(self, at + width) {
                Some((next, more)) if accessor == "as_slice()" && next == "len()" => {
                    (next, width + more)
                }
                Some((next, more)) if accessor == "as_slice()" && next == "as_ptr()" => {
                    (format!("{accessor}.{next}"), width + more)
                }
                None if accessor == "as_slice()"
                    && self.tokens.get(at + width) == Some(&Token::LBracket) =>
                {
                    ("as_slice().as_ptr()".to_string(), width)
                }
                Some((next, more))
                    if matches!(accessor.as_str(), "v" | "rem")
                        && matches!(next.as_str(), "len()" | "as_ptr()") =>
                {
                    (format!("{accessor}.{next}"), width + more)
                }
                None if matches!(accessor.as_str(), "v" | "rem")
                    && self.tokens.get(at + width) == Some(&Token::LBracket) =>
                {
                    (format!("{accessor}.as_ptr()"), width)
                }
                _ => (accessor, width),
            }
        });
        let accessor = accessor.filter(|(accessor, _)| {
            crate::surface::RUST_ITERATOR_ACCESSORS.contains(&accessor.as_str())
        });
        let Some(index) = loop_index else {
            if self.loop_block_depth == 0 {
                // Outside a loop, `iter` is the program's own name.
                return Ok(None);
            }
            // A crate's own iterator is the program's local `iter`, a struct
            // whose fields a proof reads as written.
            let user_iterator = self.rust_loop_iterators.iter().flatten().any(|iterator| {
                iterator.kind == crate::languages::interface::RustIteratorKind::User
            });
            if accessor.is_none() && user_iterator {
                return Ok(None);
            }
            let Some((accessor, width)) = accessor else {
                return Err(self.error(
                    "inside a loop, `iter` is the loop's iterator, read through Rust's own \
                     accessors (`iter.len()`, `iter.as_slice()`, a range's `iter.start`); a \
                     Rust local named `iter` is `program::iter`",
                ));
            };
            self.position += width;
            return Ok(Some(SyntaxTerm::Binding(format!("iter.{accessor}"))));
        };
        let Some((accessor, width)) = accessor else {
            return Ok(None);
        };
        let Some(iterator) = self.rust_loop_iterators.get(index).cloned().flatten() else {
            return Err(self.error(format!(
                "loop {index} advances no iterator, so `loop({index}).iter` names nothing"
            )));
        };
        self.position += width;
        crate::surface::rust_iterator_method(&iterator, &accessor)
            .map(Some)
            .map_err(|message| self.error(message))
    }

    pub(super) fn take_slice_projection(&mut self) -> Option<bool> {
        if self.peek() != Some(&Token::Dot)
            || self.tokens.get(self.position + 2) != Some(&Token::LParen)
            || self.tokens.get(self.position + 3) != Some(&Token::RParen)
        {
            return None;
        }
        let length = match self.peek_next() {
            Some(Token::Ident(method)) if method == "len" => true,
            Some(Token::Ident(method)) if method == "as_ptr" => false,
            _ => return None,
        };
        self.position += 4;
        Some(length)
    }

    /// `name.len()` or `name.as_ptr()` where `name` is a Rust `fn`'s slice
    /// parameter or slice local: consumes the method and answers the
    /// component it reads, `SliceLength(name)` or `SliceData(name)`, of the
    /// one slice the program binding holds (`design/rust-slice-values.md`,
    /// step 3b). The binding is resolved where the expression is read, as
    /// any program variable is, so a local that hides a parameter is read.
    pub(super) fn take_rust_slice_method(
        &mut self,
        name: &str,
        qualified: bool,
    ) -> Option<SyntaxTerm> {
        if !self.is_rust_slice_name(name) {
            return None;
        }
        let length = self.take_slice_projection()?;
        // A slice local that may hide a slice parameter of its spelling is
        // read, in a proof or when qualified, as the program resolves it
        // where it is read, its innermost live declaration (`program::name`).
        // Any other slice name is its current C value.
        if (qualified || self.proof_nesting > 0)
            && self
                .local_operand_type(name)
                .is_some_and(InterfaceType::is_slice_pointer)
            && self.rust_slice_parameter(name).is_some()
        {
            let string = self.rust_slice_parameter(name) == Some(InterfaceType::Str.ptr());
            let method = match (length, string) {
                (true, false) => crate::surface::RUST_SLICE_LEN,
                (false, false) => crate::surface::RUST_SLICE_AS_PTR,
                (true, true) => crate::surface::RUST_STR_LEN,
                (false, true) => crate::surface::RUST_STR_AS_PTR,
            };
            return Some(SyntaxTerm::Call {
                name: method.to_string(),
                arguments: vec![SyntaxTerm::ProgramBinding(name.to_string())].into(),
            });
        }
        let slice = Box::new(ProgramExpression::Variable(name.into()));
        Some(SyntaxTerm::ProgramExpression(if length {
            ProgramExpression::SliceLength(slice)
        } else {
            ProgramExpression::SliceData(slice)
        }))
    }

    fn rust_slice_parameter(&self, name: &str) -> Option<InterfaceType> {
        self.names
            .program_parameter_types
            .get(name)
            .copied()
            .or_else(|| {
                (name == "result")
                    .then_some(self.current_result_interface_type)
                    .flatten()
            })
            .filter(|ty| ty.is_slice_pointer())
    }

    /// Whether `name` names a Rust `fn`'s slice parameter, or, in its proof,
    /// one of its slice locals.
    pub(super) fn is_rust_slice_name(&self, name: &str) -> bool {
        self.rust_slice_parameter(name).is_some()
            || self
                .local_operand_type(name)
                .is_some_and(InterfaceType::is_slice_pointer)
    }

    /// Refuses `+` or `-` on a Rust slice read, `bytes + k`: the slice is
    /// one value, and its data pointer is `bytes.as_ptr()`.
    pub(super) fn refuse_rust_slice_arithmetic(
        &self,
        operand: &SyntaxTerm,
    ) -> Result<(), ClickError> {
        if self.rust_slice_data(operand).is_none() {
            return Ok(());
        }
        let written = crate::surface::diagnostics::describe_contract_expression(operand);
        Err(self
            .error(format!(
                "`{written}` is a slice, not a pointer: pointer arithmetic is written on its data pointer, `.as_ptr()`, as in `{}.as_ptr() + k`",
                written
                    .trim_start_matches("old(")
                    .trim_end_matches(')')
            ))
            .with_kind(ClickErrorKind::Type))
    }

    /// The data pointer of the Rust slice `expression` reads, `bytes`,
    /// `old(bytes)` or `at(point, bytes)`: `bytes.as_ptr()` read where the
    /// slice is. `None` for any other expression.
    pub(super) fn rust_slice_data(&self, expression: &SyntaxTerm) -> Option<SyntaxTerm> {
        self.rust_element_pointer(expression, false)
    }

    /// Select the thin pointer at the point of indexing. A fixed array
    /// reference is already thin, with its stride set to the whole array.
    pub(super) fn rust_element_pointer(
        &self,
        expression: &SyntaxTerm,
        arrays: bool,
    ) -> Option<SyntaxTerm> {
        match expression {
            SyntaxTerm::ProgramExpression(
                value @ ProgramExpression::Variable(crate::kernel::BindingName::Named(name)),
            ) => {
                let data = if self.is_rust_slice_name(name) {
                    ProgramExpression::SliceData(Box::new(value.clone()))
                } else if arrays && self.verifies_rust() {
                    let element = self
                        .named_operand_type(name)?
                        .pointee()?
                        .array_element_type()?;
                    crate::kernel::program_expression::array_data(
                        value.clone(),
                        element.to_kernel_type(),
                    )
                } else {
                    return None;
                };
                Some(SyntaxTerm::ProgramExpression(data))
            }
            SyntaxTerm::Old(inner) => Some(SyntaxTerm::Old(Box::new(
                self.rust_element_pointer(inner, arrays)?,
            ))),
            SyntaxTerm::At {
                selector,
                expression,
            } => Some(SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(self.rust_element_pointer(expression, arrays)?),
            }),
            _ => None,
        }
    }

    /// Parse a fixed array's length as checked `usize` arithmetic. It is
    /// part of the signature even when the sidecar supplies its own views.
    fn rust_array_bound(&mut self, minimum: u8, depth: usize) -> Result<u64, ClickError> {
        if depth >= UNARY_NESTING_LIMIT {
            return Err(self.error("Rust array length expression is nested too deeply"));
        }
        let mut length = if self.peek() == Some(&Token::LParen) {
            self.position += 1;
            let length = self.rust_array_bound(0, depth + 1)?;
            self.expect(Token::RParen)?;
            length
        } else {
            self.expect_u64("a constant Rust array length")?
        };
        loop {
            let (precedence, operation): (u8, fn(u64, u64) -> Option<u64>) = match self.peek() {
                Some(Token::Plus) => (1, u64::checked_add),
                Some(Token::Minus) => (1, u64::checked_sub),
                Some(Token::Star) => (2, u64::checked_mul),
                Some(Token::Slash) => (2, u64::checked_div),
                Some(Token::Percent) => (2, u64::checked_rem),
                _ => break,
            };
            if precedence < minimum {
                break;
            }
            self.position += 1;
            let right = self.rust_array_bound(precedence + 1, depth + 1)?;
            length = operation(length, right).ok_or_else(|| {
                self.error("Rust array length overflows usize or divides by zero")
            })?;
        }
        Ok(length)
    }

    /// `&T` and `&mut T` in a signature. The parameter is the pointer that
    /// carries the reference, as Rust's own `value` is: the contract names
    /// the referent `*value` and a field `parent.left`. `&T` is a pointer to
    /// a constant referent. The contract still states `views` or `owns`.
    #[inline(never)]
    pub(super) fn parse_rust_reference_type(&mut self) -> Result<ParsedType, ClickError> {
        self.expect(Token::Amp)?;
        self.skip_rust_lifetime();
        let mutable = if self.peek_ident() == Some("mut") {
            self.position += 1;
            true
        } else {
            false
        };
        if matches!(self.peek(), Some(Token::Amp | Token::LParen)) {
            return Err(self.error(
                "a reference to a reference or to `()` in a `fn` signature is not supported; the Rust importer refuses it",
            ));
        }
        // `&T` of an abstract type parameter is a pointer to one value of
        // it: the contract names the referent `*value`.
        if let Some(name) = self.peek_ident()
            && self.rust_abstract_type_parameters.contains(name)
            && !matches!(self.peek_next(), Some(Token::ColonColon))
        {
            let parameter = crate::kernel::TypeParameterName::intern(name);
            self.position += 1;
            return Ok(ParsedType {
                interface_type: InterfaceType::Parameter(parameter).ptr(),
                constant: false,
                pointee_constant: !mutable,
                reference: false,
            });
        }
        // `&dyn traits::Shape`, or `&T` for a crate trait's type parameter:
        // a value of a type the function does not know, whose fields it
        // cannot name.
        let dyn_trait = self.peek_ident() == Some("dyn");
        if dyn_trait {
            self.position += 1;
            self.expect_rust_path("trait name")?;
            self.parse_rust_type_arguments()?;
        }
        if dyn_trait
            || matches!(self.peek_ident(), Some(name) if self.rust_trait_type_parameters.contains(name))
                && !matches!(self.peek_next(), Some(Token::ColonColon))
        {
            if !dyn_trait {
                self.position += 1;
            }
            return Ok(ParsedType {
                interface_type: InterfaceType::Opaque.ptr(),
                constant: false,
                pointee_constant: !mutable,
                reference: false,
            });
        }
        // A reference to a box points at the box's address.
        let word = |offset: usize, expected: &str| matches!(self.tokens.get(self.position + offset), Some(Token::Ident(w)) if w == expected);
        if word(0, "Box") && self.tokens.get(self.position + 1) == Some(&Token::LessThan) {
            let boxed = self.parse_rust_type()?;
            // A reference to a box of a scalar, `&Box<u32>`, is a `uint32**`.
            let interface_type = boxed.interface_type.ptr();
            return Ok(ParsedType {
                interface_type,
                constant: false,
                pointee_constant: !mutable,
                reference: false,
            });
        }
        // The reference designates the whole array. Indexing separately
        // projects its element pointer, so different bounds stay distinct.
        if self.peek() == Some(&Token::LBracket) {
            self.position += 1;
            let spelling = self.expect_rust_type_name("array element type")?;
            let Some(element) = rust_scalar_type(&spelling) else {
                return Err(self.error(format!(
                    "an array of `{spelling}` in a `fn` signature is not supported; the Rust importer reads arrays of scalars only"
                )));
            };
            self.expect(Token::Semicolon)?;
            let length = self.rust_array_bound(0, 0)?;
            self.expect(Token::RBracket)?;
            let length = u32::try_from(length)
                .map_err(|_| self.error("Rust array length exceeds modeled storage"))?;
            return Ok(ParsedType {
                interface_type: element.array(length).ptr(),
                constant: false,
                pointee_constant: !mutable,
                reference: false,
            });
        }
        let spelling = self.expect_rust_type_name("type")?;
        if let Some(enum_type) = self.rust_enum_types.get(&spelling).copied() {
            return Ok(ParsedType {
                interface_type: InterfaceType::Parameter(enum_type).ptr(),
                constant: false,
                pointee_constant: !mutable,
                reference: false,
            });
        }
        Ok(match rust_scalar_type(&spelling) {
            Some(scalar) => {
                let interface_type = scalar.ptr();
                ParsedType {
                    interface_type,
                    constant: false,
                    pointee_constant: !mutable,
                    reference: false,
                }
            }
            None => ParsedType {
                interface_type: InterfaceType::struct_type(&spelling).ptr(),
                constant: false,
                pointee_constant: !mutable,
                reference: false,
            },
        })
    }

    /// A Rust type in a signature: an integer or float type, `bool`, `()`,
    /// or a struct by name.
    /// A function-pointer type, `fn(i32, u32) -> bool`, of scalar parameters
    /// and a scalar or unit result.
    /// A `&dyn Fn(i32) -> i32`, a callable value of the same type as the
    /// `fn` pointer of its parameters and result.
    fn parse_rust_dyn_fn_type(&mut self) -> Result<InterfaceType, ClickError> {
        self.expect(Token::Amp)?;
        self.skip_rust_lifetime();
        self.expect_ident_spelling("dyn")?;
        if self.peek_ident() != Some("Fn") {
            return Err(self.error("a `&dyn` parameter is supported only for `Fn(...) -> ...`"));
        }
        self.position += 1;
        self.parse_rust_callable_signature()
    }

    /// An `impl Fn(i32) -> i32`, a callable value as `&dyn Fn` is.
    fn parse_rust_impl_fn_type(&mut self) -> Result<InterfaceType, ClickError> {
        self.expect_ident_spelling("impl")?;
        if self.peek_ident() != Some("Fn") {
            return Err(self.error("an `impl` parameter is supported only for `Fn(...) -> ...`"));
        }
        self.position += 1;
        self.parse_rust_callable_signature()
    }

    fn parse_rust_fn_pointer_type(&mut self) -> Result<InterfaceType, ClickError> {
        self.expect_ident_spelling("fn")?;
        self.parse_rust_callable_signature()
    }

    /// The parameter list and result of a callable type, after `fn` or `Fn`.
    fn parse_rust_callable_signature(&mut self) -> Result<InterfaceType, ClickError> {
        self.expect(Token::LParen)?;
        let mut parameters = Vec::new();
        while self.peek() != Some(&Token::RParen) {
            let parsed = self.parse_rust_type()?;
            if parsed.interface_type == InterfaceType::Void
                || parsed.interface_type.is_thin_pointer()
                || parsed.reference
            {
                return Err(self.error("a `fn` pointer type takes scalar parameters"));
            }
            parameters.push(crate::languages::interface::CallbackParameter::new(
                parsed.interface_type,
                false,
            ));
            if self.peek() != Some(&Token::Comma) {
                break;
            }
            self.position += 1;
        }
        self.expect(Token::RParen)?;
        let result = if self.peek() == Some(&Token::Arrow) {
            self.position += 1;
            let parsed = self.parse_rust_type()?;
            if parsed.interface_type.is_thin_pointer() || parsed.reference {
                return Err(self.error("a `fn` pointer type returns a scalar or `()`"));
            }
            parsed.interface_type
        } else {
            InterfaceType::Void
        };
        let signature =
            crate::languages::interface::CallbackInterface::new(result, parameters, false);
        Ok(signature.pointer_type())
    }

    pub(super) fn parse_rust_type(&mut self) -> Result<ParsedType, ClickError> {
        self.parse_rust_type_with_products(false)
    }

    fn parse_rust_type_with_products(&mut self, product: bool) -> Result<ParsedType, ClickError> {
        let scalar = |interface_type| ParsedType {
            interface_type,
            constant: false,
            pointee_constant: false,
            reference: false,
        };
        if self.peek() == Some(&Token::LParen) && self.peek_next() == Some(&Token::RParen) {
            self.position += 2;
            return Ok(scalar(InterfaceType::Void));
        }
        // A tuple of integers, `bool`s and slices of scalars, `(u32, bool)`,
        // `(&[u8], &[u8])` or `(&mut [u8], &mut [u8])`, is the value of
        // Click's tuple datatype at those types (`design/tuples.md`, steps
        // T2 and T3), as the Rust importer reads a tuple program value. A
        // slice owns nothing itself, so a component that is one is the wide
        // value a slice parameter is, shared or mutable alike.
        if self.peek() == Some(&Token::LParen) {
            let at = self.error_context();
            let components = self.parse_tuple_components(|parser| {
                if parser.peek() == Some(&Token::Amp)
                    && let Some(slice) = parser.take_rust_slice_value_type()?
                {
                    return Ok(Some(slice.to_kernel_type()));
                }
                let reference = parser.peek() == Some(&Token::Amp);
                let component = parser.parse_rust_type()?;
                let interface_type = component.interface_type;
                // Only a resolved product supplies authority and expiry for
                // a sized reference or an enum containing one.
                if product && (reference || matches!(interface_type, InterfaceType::Parameter(ty) if ty.is_enum())) {
                    return Ok(Some(interface_type.to_kernel_type()));
                }
                // A borrowed library slice is one opaque program value.
                let slice_handle = matches!(interface_type, InterfaceType::Parameter(ty)
                    if !ty.is_type_parameter() && standard_library::is_range_handle(ty.algebraic_type().name()));
                let scalar_component = matches!(
                    interface_type,
                    InterfaceType::Int8
                        | InterfaceType::Int16
                        | InterfaceType::Int32
                        | InterfaceType::Int64(_)
                        | InterfaceType::UInt8
                        | InterfaceType::UInt16
                        | InterfaceType::UInt32
                        | InterfaceType::UInt64(_)
                        | InterfaceType::Bool
                );
                Ok((!component.reference
                    && component.interface_type.base_type().struct_name().is_none()
                    && (scalar_component || slice_handle))
                    .then(|| interface_type.to_kernel_type()))
            })?;
            let Some(kernel_components) = components.into_iter().collect::<Option<Vec<_>>>() else {
                return Err(self.error_at(
                    at,
                    "a tuple in a `fn` signature holds integers, `bool`s and slices only: a \
                     reference to a sized value, struct, enum or tuple component is not supported yet",
                ));
            };
            return Ok(scalar(InterfaceType::Parameter(
                crate::kernel::TypeParameterName::of(&crate::surface::tuples::program_kernel_type(
                    &kernel_components,
                )),
            )));
        }
        if self.peek() == Some(&Token::Amp) {
            return self.parse_rust_reference_type();
        }
        if self.peek() == Some(&Token::LBracket) {
            return Err(self.error(
                "an array or slice passed by value in a `fn` signature is not supported; the Rust importer refuses it",
            ));
        }
        if let Some(name) = self.peek_ident()
            && self.rust_abstract_type_parameters.contains(name)
            && self.peek_next() != Some(&Token::ColonColon)
        {
            let parameter = crate::kernel::TypeParameterName::intern(name);
            self.position += 1;
            return Ok(scalar(InterfaceType::Parameter(parameter)));
        }
        if let Some(name) = self.peek_ident()
            && let Some(enum_type) = self.rust_enum_types.get(name).copied()
            && self.peek_next() != Some(&Token::ColonColon)
        {
            self.position += 1;
            return Ok(scalar(InterfaceType::Parameter(enum_type)));
        }
        // A box's direct value is the address of its contents.
        if self.peek_ident() == Some("Box") && self.peek_next() == Some(&Token::LessThan) {
            self.position += 2;
            // A box of a box, `Box<Box<u32>>`, is the address of the inner
            // box's address, a `uint32**`.
            if matches!(self.peek(), Some(Token::Ident(w)) if w == "Box")
                && self.peek_next() == Some(&Token::LessThan)
            {
                let inner = self.parse_rust_type()?;
                if self.peek() == Some(&Token::ShiftRight) {
                    self.tokens[self.position] = Token::GreaterThan;
                } else {
                    self.expect(Token::GreaterThan)?;
                }
                let interface_type = inner.interface_type.ptr();
                return Ok(ParsedType {
                    interface_type,
                    constant: false,
                    pointee_constant: false,
                    reference: false,
                });
            }
            let spelling = self.expect_rust_type_name("boxed type")?;
            if self.peek() == Some(&Token::ShiftRight) {
                self.tokens[self.position] = Token::GreaterThan;
            } else {
                self.expect(Token::GreaterThan)?;
            }
            // A box of a scalar, `Box<u32>`, is the address of its value.
            if let Some(pointer) = rust_scalar_type(&spelling).map(InterfaceType::ptr) {
                return Ok(scalar(pointer));
            }
            // So is a box of a value of a type parameter, `Box<T>`, as `&T` is.
            if self.rust_abstract_type_parameters.contains(&spelling) {
                return Ok(scalar(
                    InterfaceType::Parameter(crate::kernel::TypeParameterName::intern(&spelling))
                        .ptr(),
                ));
            }
            return Ok(ParsedType {
                interface_type: InterfaceType::struct_type(&spelling).ptr(),
                constant: false,
                pointee_constant: false,
                reference: false,
            });
        }
        let spelling = self.expect_rust_type_name("type")?;
        // An instance of a library enum, `Option<u32>`, by its importer name.
        if let Some(enum_type) = self.rust_enum_types.get(&spelling).copied() {
            return Ok(scalar(InterfaceType::Parameter(enum_type)));
        }
        Ok(match rust_scalar_type(&spelling) {
            Some(interface_type) => scalar(interface_type),
            None => ParsedType {
                interface_type: InterfaceType::struct_type(&spelling),
                constant: false,
                pointee_constant: false,
                reference: false,
            },
        })
    }

    /// A resource parameter can carry an imported enum as one program
    /// value. Use the complete source type, just as in a Rust signature.
    pub(super) fn rust_enum_parameter(&mut self) -> Result<Option<ParsedType>, ClickError> {
        let Some(head) = self.peek_ident() else {
            return Ok(None);
        };
        if !matches!(self.peek_next(), Some(Token::LessThan | Token::ColonColon)) {
            if self
                .rust_enum_types
                .get(head)
                .is_some_and(|ty| ty.is_enum())
            {
                return self.parse_rust_type().map(Some);
            }
            return Ok(None);
        }
        let start = self.position;
        let parsed = self.expect_rust_nested_type_name();
        self.position = start;
        let Ok((name, closes_enclosing)) = parsed else {
            return Ok(None);
        };
        if closes_enclosing || !self.rust_enum_types.contains_key(&name) {
            return Ok(None);
        }
        self.parse_rust_type().map(Some)
    }

    /// A generic pattern's fields have the types of this scrutinee's
    /// instance. Resolve member access through a payload such as a boxed
    /// record while parsing the arm, before lowering its field offsets.
    pub(super) fn bind_program_payloads<'a>(
        &mut self,
        scrutinee: &SyntaxTerm,
        variant: &str,
        bindings: impl Iterator<Item = Option<&'a str>>,
    ) {
        if !self.verifies_rust() {
            return;
        }
        let Some(InterfaceType::Parameter(ty)) = self.contract_place_type(scrutinee) else {
            return;
        };
        if !crate::surface::holds_spec_value(ty) {
            return;
        }
        let ty = ty.algebraic_type();
        let Some(variant) = ty.variant(variant) else {
            return;
        };
        for (binding, field) in bindings.zip(&variant.fields) {
            let Some(name) = binding else {
                continue;
            };
            let interface_type = match generics::click_type_from_algebraic_value_type(field) {
                ClickType::Program(ty) => ty,
                // Like a logical accessor, a pattern can supply an inline
                // record or another nested program value.
                ClickType::Algebraic(application) => {
                    let Some(&Some(carrier)) = self.rust_load_types.get(&application) else {
                        continue;
                    };
                    InterfaceType::Parameter(carrier)
                }
                _ => continue,
            };
            self.names.bind_arm_type(
                name.to_string(),
                AlgebraicFieldType::C {
                    interface_type,
                    object_class: interface_type.pointer_object_class(),
                },
            );
        }
    }

    /// Read a scalar or raw pointer binder in Rust syntax. Slice binders
    /// have already been handled by `take_rust_slice_value_type`.
    #[inline(never)]
    pub(super) fn parse_rust_click_type(&mut self) -> Result<Option<ParsedType>, ClickError> {
        if !self.verifies_rust() {
            return Ok(None);
        }
        if self.peek() == Some(&Token::Amp) {
            return Err(self.error(
                "a pure function, predicate or theorem takes values, not references; write a pointer `*const T` or `*mut T`, or a slice `&[T]`",
            ));
        }
        let scalar = |interface_type, pointee_constant| ParsedType {
            interface_type,
            constant: false,
            pointee_constant,
            reference: false,
        };
        if self.peek() == Some(&Token::Star) {
            let mutable = match self.peek_next() {
                Some(Token::Ident(word)) if word == "const" => false,
                Some(Token::Ident(word)) if word == "mut" => true,
                _ => return Err(self.error("a Rust pointer type is `*const T` or `*mut T`")),
            };
            self.position += 2;
            // A raw pointer to a value of an abstract type parameter,
            // `*mut T`, as a `fn` signature reads `&mut T`.
            if let Some(name) = self.peek_ident()
                && self.rust_abstract_type_parameters.contains(name)
                && self.peek_next() != Some(&Token::ColonColon)
            {
                let parameter = crate::kernel::TypeParameterName::intern(name);
                self.position += 1;
                return Ok(Some(ParsedType {
                    interface_type: InterfaceType::Parameter(parameter).ptr(),
                    constant: false,
                    pointee_constant: !mutable,
                    reference: false,
                }));
            }
            // A raw pointer to a box, `*mut Box<u32>`, the binder of a box of
            // a box's type resource: the address of the box's address.
            if self.peek_ident() == Some("Box") && self.peek_next() == Some(&Token::LessThan) {
                let boxed = self.parse_rust_type()?;
                let interface_type = boxed.interface_type.ptr();
                return Ok(Some(ParsedType {
                    interface_type,
                    constant: false,
                    pointee_constant: !mutable,
                    reference: false,
                }));
            }
            // A raw pointer in a resource uses the same carrier as a
            // reference in a signature, including Option<Box<T>>.
            if self
                .peek_ident()
                .is_some_and(|word| rust_scalar_type(word).is_none())
            {
                let spelling = self.expect_rust_type_name("pointee type")?;
                let pointee = self
                    .rust_enum_types
                    .get(&spelling)
                    .copied()
                    .map(InterfaceType::Parameter)
                    .unwrap_or_else(|| InterfaceType::struct_type(&spelling));
                return Ok(Some(ParsedType {
                    interface_type: pointee.ptr(),
                    constant: false,
                    pointee_constant: !mutable,
                    reference: false,
                }));
            }
            let spelling = self.expect_ident("pointee type")?;
            let Some(interface_type) = rust_scalar_type(&spelling)
                // A resource can cover the cell of any scalar, including
                // a bool. Pure functions retain their binder restrictions.
                .filter(|pointee| self.in_resource_definition || *pointee != InterfaceType::Bool)
                .map(InterfaceType::ptr)
            else {
                return Err(self.error(format!(
                    "a pointer to `{spelling}` is not a Click binder type; a Rust sidecar's binder may point at an integer or float scalar"
                )));
            };
            return Ok(Some(scalar(interface_type, !mutable)));
        }
        // The logical argument of an enum is the direct value of the
        // declared type. Retain source ownership separately.
        if self.peek_ident() == Some("Box") && self.peek_next() == Some(&Token::LessThan) {
            return self.parse_rust_type().map(Some);
        }
        if let Some(ty) = self
            .peek_ident()
            .and_then(|name| self.rust_enum_types.get(name))
            .copied()
            && self
                .peek_ident()
                .is_some_and(crate::languages::rust::names::is_rust_name)
        {
            self.position += 1;
            return Ok(Some(scalar(InterfaceType::Parameter(ty), false)));
        }
        // A Rust function's abstract type parameter is the C type its values
        // have in the program, so `Option<T>` names the program's instance.
        if let Some(name) = self.peek_ident()
            && self.rust_abstract_type_parameters.contains(name)
            && self.peek_next() != Some(&Token::ColonColon)
        {
            let parameter = crate::kernel::TypeParameterName::intern(name);
            self.position += 1;
            let mut ty = InterfaceType::Parameter(parameter);
            // Expanded logical binders and datatype arguments use Click's
            // pointer spelling, T*, also for a Rust function's rigid T.
            while self.peek() == Some(&Token::Star) {
                self.position += 1;
                ty = ty.ptr();
            }
            return Ok(Some(scalar(ty, false)));
        }
        let Some(interface_type) = self.peek_ident().and_then(rust_scalar_type) else {
            return Ok(None);
        };
        self.position += 1;
        Ok(Some(scalar(interface_type, false)))
    }

    /// `expr as T` in a Rust sidecar is the scalar cast `(T)expr`. It binds
    /// tighter than a binary operator and looser than a unary one, as in
    /// Rust. `as` followed by anything but a scalar type is left for the
    /// clause that owns it (for example `verifying "f.c" as f`).
    #[inline(never)]
    /// The casts after a unary operand, `e as T`, left to right. Click's
    /// cast is written after its operand: an integer target bare,
    /// `x as uint32`, a pointer target parenthesized, `p as (uint8 *)` or
    /// `p as (struct node *)`. A Rust source's sidecar also writes Rust's
    /// scalar names, `x as u32`. An `as` followed by anything else is left
    /// for the clause that owns it (for example `verifying "f.c" as f`).
    pub(super) fn parse_casts(
        &mut self,
        mut operand: SyntaxTerm,
    ) -> Result<SyntaxTerm, ClickError> {
        loop {
            if self.peek_ident() != Some("as") {
                return Ok(operand);
            }
            match self.peek_next() {
                Some(Token::Ident(name)) if click_numeric_cast_type(name).is_some() => {
                    let target_type = click_numeric_cast_type(name).expect("checked above");
                    self.position += 2;
                    operand = self.lower_click_cast(target_type, operand)?;
                    continue;
                }
                // Click's untyped pointer is one name, so its cast target is
                // bare, `p as Pointer`, as a numeric one is.
                Some(Token::Ident(name)) if name == UNTYPED_POINTER_TYPE => {
                    self.position += 2;
                    operand = self.lower_click_cast(ProgramType::Opaque.ptr(), operand)?;
                    continue;
                }
                Some(Token::LParen) => {
                    self.position += 1;
                    if let Some(cast) = self.peek_struct_pointer_cast() {
                        self.consume_struct_pointer_cast(&cast)?;
                        operand = self.lower_struct_pointer_cast(cast, operand)?;
                        continue;
                    }
                    if self.starts_contract_scalar_cast() {
                        self.position += 1;
                        let (target_type, constant, volatile) = self.parse_click_cast_type()?;
                        if !target_type.is_thin_pointer() {
                            return Err(self.error(
                                "a numeric cast target is written without parentheses: `e as uint32`; only a pointer target is parenthesized, `e as (uint8 *)`",
                            ));
                        }
                        self.expect(Token::RParen)?;
                        operand = self.lower_qualified_click_cast(
                            target_type,
                            constant,
                            volatile,
                            operand,
                        )?;
                        continue;
                    }
                    self.position -= 1;
                    return Ok(operand);
                }
                // A Rust raw pointer type, `b as *mut u32`: a box's address
                // alone, its direct part.
                Some(Token::Star) if self.verifies_rust() => {
                    let start = self.position;
                    self.position += 1;
                    let Some(parsed) = self.parse_rust_click_type()? else {
                        self.position = start;
                        return Ok(operand);
                    };
                    operand = self.lower_qualified_click_cast(
                        parsed.interface_type.to_kernel_type(),
                        parsed.pointee_constant,
                        false,
                        operand,
                    )?;
                    continue;
                }
                Some(Token::Ident(name))
                    if self.verifies_rust() && rust_scalar_type(name).is_some() => {}
                _ => return Ok(operand),
            }
            self.position += 1;
            let target = self.expect_ident("type")?;
            if target == "bool" {
                return Err(self
                    .error("Rust does not cast to `bool`; compare with zero instead, `(x != 0)`"));
            }
            let target_type = rust_scalar_type(&target)
                .expect("checked above")
                .to_kernel_type();
            // An integer cast consumes the value its operand observes, as a
            // Click-spelled integer cast does: the operand may read
            // historical `old(...)` and `at(...)` values, or be a value of
            // the Click library such as `iter.len()`. Other targets stay
            // current C expressions.
            let integer_target =
                crate::kernel::MachineIntegerType::from_program_type(target_type).is_some();
            if !integer_target && contract_expression_as_program_expression(&operand).is_none() {
                return Err(self.error("scalar cast expects a current C expression; put old(...) around the whole cast for an entry-state value"));
            }
            // Keep the same operand-bearing representation as a C-style
            // scalar cast, including its proof-expression identity.
            operand = SyntaxTerm::CUnary {
                operand: Box::new(operand),
                op: CUnaryOp::Cast(CastShape::new(
                    target_type,
                    crate::kernel::IntegerCastMode::CConversion,
                )),
            };
        }
    }
}

/// The numeric type a bare Click cast target names, `x as uint32` or `x as float`.
pub(super) fn click_numeric_cast_type(name: &str) -> Option<ProgramType> {
    Some(match name {
        "float" => ProgramType::Float32,
        "double" => ProgramType::Float64,
        "int8" => ProgramType::Int8,
        "uint8" => ProgramType::UInt8,
        "int16" => ProgramType::Int16,
        "uint16" => ProgramType::UInt16,
        "int32" => ProgramType::Int32,
        "uint32" => ProgramType::UInt32,
        "int64" => ProgramType::Int64,
        "uint64" => ProgramType::UInt64,
        "int128" => ProgramType::Int128,
        "uint128" => ProgramType::UInt128,
        _ => return None,
    })
}

/// The C type a Rust scalar type name denotes.
impl Parser {}

pub(super) fn rust_scalar_type(name: &str) -> Option<InterfaceType> {
    Some(match name {
        "bool" => InterfaceType::Bool,
        "i8" => InterfaceType::Int8,
        "i16" => InterfaceType::Int16,
        "i32" => InterfaceType::Int32,
        "i64" | "isize" => InterfaceType::Int64(LongRank::Long),
        "i128" => InterfaceType::Int128,
        "u8" => InterfaceType::UInt8,
        "u16" => InterfaceType::UInt16,
        "u32" => InterfaceType::UInt32,
        "u64" | "usize" => InterfaceType::UInt64(LongRank::Long),
        "u128" => InterfaceType::UInt128,
        "f32" => InterfaceType::Float32,
        "f64" => InterfaceType::Float64,
        _ => return None,
    })
}

/// Migration hint for a rejected C-style contract. The old pointer and
/// length convention is recognized only to suggest a Rust spelling.
pub(super) fn rust_signature_hint(parsed: &ParsedFunctionSignature) -> Option<String> {
    let signature = &parsed.signature;
    if signature
        .parameters()
        .iter()
        .any(|p| p.struct_name().is_some())
        || signature.return_type.base_type().struct_name().is_some()
    {
        return None;
    }
    let scalar_name = |interface_type| {
        [
            "bool", "i8", "i16", "i32", "isize", "i128", "u8", "u16", "u32", "usize", "u128",
            "f32", "f64",
        ]
        .into_iter()
        .find(|name| rust_scalar_type(name) == Some(interface_type))
    };
    let name = crate::languages::rust::names::rust_display_name(&signature.name)
        .unwrap_or_else(|| signature.name.clone());
    // An importer name that is no path, or an operator method's qualified
    // form, has no `fn` spelling.
    if name.starts_with("__rust_q") || name.starts_with('<') {
        return None;
    }
    let mut parameters = Vec::new();
    let mut index = 0;
    while let Some(parameter) = signature.parameters.get(index) {
        let spelling = if let Some(pointee) = parameter.interface_type().pointee_type() {
            let reference = if parameter.pointee_constant {
                "&"
            } else {
                "&mut "
            };
            let base = scalar_name(pointee)?;
            let slice = signature.parameters.get(index + 1).is_some_and(|length| {
                // This diagnostic is for rejected C-shaped Rust signatures.
                // Recognize the old spelling only to suggest its replacement.
                length.name.strip_suffix("_len") == Some(parameter.name.as_str())
                    && matches!(length.interface_type(), InterfaceType::UInt64(_))
            });
            if slice {
                index += 1;
                format!("{reference}[{base}]")
            } else {
                format!("{reference}{base}")
            }
        } else {
            scalar_name(parameter.interface_type())?.to_string()
        };
        parameters.push(format!("{}: {spelling}", parameter.name));
        index += 1;
    }
    let return_type = if signature.return_type == InterfaceType::Void {
        String::new()
    } else {
        format!(" -> {}", scalar_name(signature.return_type)?)
    };
    Some(format!("fn {name}({}){return_type}", parameters.join(", ")))
}

#[test]
fn nested_arguments_are_bound_only_by_their_own_rust_signature() {
    let mut parser = Parser::new("fn m::f<U>(x: Option<Box<T>>) -> Option<U>").unwrap();
    parser.language = SourceLanguage::Rust;
    let Err(error) = parser.parse_rust_function_signature() else {
        panic!("the signature declares only U");
    };
    assert_eq!(error.kind(), ClickErrorKind::Type);
    assert!(
        error
            .message()
            .contains("undeclared Rust type parameter `T`"),
        "{error}"
    );
}

#[cfg(test)]
mod call_selector_tests {
    use super::*;
    use crate::languages::rust::names;

    /// The step a Rust sidecar's code region `written` parses to, and that
    /// step as a diagnostic prints it.
    fn parse_and_print(written: &str) -> (Vec<SourcePathStep>, String) {
        let mut parser = Parser::new(written).unwrap();
        parser.language = SourceLanguage::Rust;
        let region = parser.parse_code_region_ref().unwrap();
        assert_eq!(parser.peek(), None, "{written} is read whole");
        let printed = names::display_rust_names(
            &crate::surface::diagnostics::describe_code_region_ref(&region),
        )
        .into_owned();
        let CodeRegionRef::Path(steps) = region else {
            panic!("{written} is a source path");
        };
        (steps, printed)
    }

    #[test]
    fn a_call_field_keeps_its_identity_when_replayed_with_rust_spelling() {
        use crate::surface::diagnostics::{CapturedRustSpelling, enter_rust_spelling};

        let parse_field = |source: &str| {
            let mut parser = Parser::new(source).unwrap();
            parser.language = SourceLanguage::Rust;
            let expression = parser.parse_contract_expression().unwrap();
            assert_eq!(parser.peek(), None);
            assert!(contract_expression_as_program_expression(&expression).is_none());
            expression
        };
        let file = crate::surface::parser::parse(
            r#"verifying "boxes.rs"; fn read(x: u32) -> u32 { ensures result == x; }"#,
        )
        .unwrap();
        let saved = CapturedRustSpelling::capture();
        let read = "call(Box::new<boxed::Cell>, 0).result.value";
        enter_rust_spelling(None);
        let original = parse_field(read);
        enter_rust_spelling(Some(file.function_blocks()[0].signature()));
        assert_eq!(original, parse_field(read));
        assert_ne!(
            original,
            parse_field("call(Box::new<boxed::Cell>, 1).result.value")
        );
        assert_ne!(
            original,
            parse_field("call(Box::new<boxed::Cell>, 0).result.other")
        );
        saved.install();
    }

    /// The path of a method in another module's `impl` block omits that
    /// module, so the selector keeps the name it can be read back from.
    #[test]
    fn a_selector_whose_path_omits_a_module_is_printed_with_its_exact_name() {
        use crate::surface::diagnostics::{CapturedRustSpelling, enter_rust_spelling};

        let file = crate::surface::parser::parse(
            r#"verifying "sum.rs"; fn read(x: u32) -> u32 { ensures result == x; }"#,
        )
        .unwrap();
        let constant = names::inherent_method_name(
            Some(&names::qualified_name(["adler2", "algo"])),
            &names::qualified_name(["adler2", "Adler32"]),
            &names::method_path_name(&["compute", "CHUNK_SIZE"]),
        );
        let steps = vec![SourcePathStep::Call(constant, 0)];
        let saved = CapturedRustSpelling::capture();
        enter_rust_spelling(Some(file.function_blocks()[0].signature()));
        let printed = crate::surface::diagnostics::describe_code_region_ref(&CodeRegionRef::Path(
            steps.clone(),
        ));
        saved.install();
        assert_eq!(parse_and_print(&printed).0, steps);
    }

    #[test]
    fn a_rust_call_selector_names_its_function_as_the_importer_does() {
        let cell = names::qualified_name(["box_fields", "Cell"]);
        let mut drop = names::qualified_name(["Box", "drop"]);
        names::push_type_argument(&mut drop, &cell);
        let (steps, printed) = parse_and_print("call(Box::drop<box_fields::Cell>, 1)");
        assert_eq!(steps, [SourcePathStep::Call(drop, 1)]);
        assert_eq!(printed, "call(Box::drop<box_fields::Cell>, 1)");
        // A turbofish names the same instance.
        let (turbofish, _) = parse_and_print("call(Box::drop::<box_fields::Cell>, 1)");
        assert_eq!(turbofish, steps);
        // Nested type arguments close with `>>`.
        let mut boxed = String::from("Box");
        names::push_type_argument(&mut boxed, "u32");
        let mut new = names::qualified_name(["Box", "new"]);
        names::push_type_argument(&mut new, &boxed);
        let (nested, _) = parse_and_print("call(Box::new<Box<u32>>, 0)");
        assert_eq!(nested, [SourcePathStep::Call(new, 0)]);
        let (option, _) = parse_and_print("call(Option::unwrap<Option<u32>>, 0)");
        let mut unwrap = names::qualified_name(["Option", "unwrap"]);
        names::push_type_argument(&mut unwrap, &names::option_type_name("u32"));
        assert_eq!(option, [SourcePathStep::Call(unwrap, 0)]);
        // A path without type arguments is the importer's path name.
        let (path, printed) = parse_and_print("call(str::as_bytes, 0)");
        assert_eq!(
            path,
            [SourcePathStep::Call(
                names::qualified_name(["str", "as_bytes"]),
                0
            )]
        );
        assert_eq!(printed, "call(str::as_bytes, 0)");
    }

    #[test]
    fn a_printed_rust_call_selector_reads_back_as_itself() {
        for written in [
            "statement(1).call(Box::new<box_fields::Cell>, 0)",
            "call(Box::drop<box_fields::Cell>, 1)",
            "call(Option::unwrap<u32>, 0)",
            "call(cells::read<i32>, 2)",
            "call(cells::Cell<i32>::get, 0)",
            "call(Guard_drop, 0)",
        ] {
            assert_eq!(parse_and_print(written).1, written);
        }
    }
}

//! `<[T]>::split_at` on a shared slice of integers and `<[T]>::split_at_mut`
//! on a mutable one: calls of the library's `slice::split_at<T>` and
//! `slice::split_at_mut<T>`, whose contracts return the pair of subslices
//! (`library/rust/core.interface.click`, `design/tuples.md`, step T3). The
//! callee is checked by identity and signature, as every core method is.
use super::protocol::variable;
use super::*;

/// Whether `ty` is a slice of the declaration's type parameter borrowed
/// as `kind`, `&[T]` or `&mut [T]`.
fn generic_slice(ty: &a::Ty, kind: a::RefKind) -> bool {
    matches!(ty.kind(), a::TyKind::Ref(_, pointee, k) if *k == kind
        && matches!(pointee.kind(), a::TyKind::Slice(element, _) if variable(element)))
}

impl Adapter<'_> {
    /// Whether `ty` is the builtin pair whose components both satisfy
    /// `component`.
    pub(super) fn builtin_pair(&self, ty: &a::Ty, component: impl Fn(&a::Ty) -> bool) -> bool {
        let a::TyKind::Adt(r) = ty.kind() else {
            return false;
        };
        let Some(decl) = self.krate.type_decls.get(r.id) else {
            return false;
        };
        r.builtin == Some(a::BuiltinAdt::Tuple)
            && matches!(decl.src, a::TypeSource::Builtin(a::BuiltinAdt::Tuple))
            && !decl.item_meta.is_local
            && matches!(decl.item_meta.name.name.as_slice(), [a::PathElem::Builtin(a::BuiltinPathElem::Tuple(2), d)] if d.is_zero())
            && decl.generics.types.len() == 2
            && decl.generics.regions.is_empty()
            && decl.generics.const_generics.is_empty()
            && matches!(&decl.kind, a::TypeDeclKind::Struct(fields) if fields.len() == 2
                && fields.iter().enumerate().all(|(index, field)|
                    matches!(field.ty.kind(), a::TyKind::TypeVar(a::DeBruijnVar::Bound(depth, id)) if depth.index == 0 && id.index() == index)))
            && r.generics.regions.is_empty()
            && r.generics.const_generics.is_empty()
            && r.generics.types.len() == 2
            && r.generics.types.iter().all(component)
    }

    /// The external function a call of `<[T]>::split_at` on a shared slice
    /// of integers, or of `<[T]>::split_at_mut` on a mutable one, calls: the
    /// library's `slice::split_at<T>` or `slice::split_at_mut<T>` at the
    /// element type.
    pub(super) fn slice_split_at_call(
        &self,
        callee: &a::FunDecl,
        pointer: &a::FnPtr,
        call: &a::Call,
    ) -> Result<Option<String>, String> {
        let mutable = match callee.item_meta.name.name.last() {
            _ if callee.item_meta.is_local => return Ok(None),
            Some(a::PathElem::Ident(name, _)) if name == "split_at" => false,
            Some(a::PathElem::Ident(name, _)) if name == "split_at_mut" => true,
            _ => return Ok(None),
        };
        let (method_name, kind, core_method) = if mutable {
            (
                "split_at_mut",
                a::RefKind::Mut,
                super::super::standard_library::SLICE_SPLIT_AT_MUT,
            )
        } else {
            (
                "split_at",
                a::RefKind::Shared,
                super::super::standard_library::SLICE_SPLIT_AT,
            )
        };
        let refused = || unsupported(&format!("{method_name} declaration/type mismatch"));
        let declared = matches!(callee.item_meta.name.name.as_slice(), [
                a::PathElem::Ident(core, c),
                a::PathElem::Ident(slice, s),
                a::PathElem::Impl(a::ImplElem::Ty(receiver)),
                a::PathElem::Ident(method, m),
            ] if core == "core" && slice == "slice" && method == method_name
                && c.is_zero() && s.is_zero() && m.is_zero()
                && matches!(receiver.skip_binder.kind(), a::TyKind::Slice(element, _) if variable(element)));
        if !declared
            || !matches!(callee.src, a::FunSource::Normal)
            || callee.signature.is_unsafe
            || callee.signature.is_variadic
            || callee.signature.abi != a::Abi::Rust
            || call.safety == a::CallSafety::Unsafe
            || callee.generics.regions.len() != 1
            || callee.generics.types.len() != 1
            || !callee.generics.const_generics.is_empty()
            || pointer.generics.regions.len() != 1
            || pointer.generics.types.len() != 1
            || !pointer.generics.const_generics.is_empty()
            || !matches!(callee.signature.inputs.as_slice(), [slice, size]
                if generic_slice(slice, kind) && self.ty(size).ok() == Some(Type::Usize))
            || !self.builtin_pair(&callee.signature.output, |component| {
                component == &callee.signature.inputs[0]
            })
        {
            return Err(refused());
        }
        // The contract is generic: a slice of any integer element splits,
        // a byte slice as a `ByteSlice` and any other as a `ScalarSlice`,
        // the types `&[T]` and `&mut [T]` parameters have.
        let element = self.ty(&pointer.generics.types[0])?;
        let slice = match element {
            Type::U8 => Type::ByteSlice { mutable },
            _ if element.is_integer() => Type::ScalarSlice {
                element: Box::new(element.clone()),
                mutable,
            },
            _ => {
                return Err(unsupported(&format!(
                    "{method_name} of a slice of other than integers"
                )));
            }
        };
        let [receiver, midpoint] = call.args.as_slice() else {
            return Err(unsupported(&format!("{method_name} arity")));
        };
        if self.ty(receiver.ty())? != slice || self.ty(midpoint.ty())? != Type::Usize {
            return Err(unsupported(&format!("{method_name} argument types")));
        }
        let pair = Type::Tuple {
            components: vec![slice.clone(), slice.clone()],
        };
        if !self.builtin_pair(&call.dest.ty, |component| {
            self.ty(component).ok().as_ref() == Some(&slice)
        }) || self.ty(&call.dest.ty)? != pair
        {
            return Err(unsupported(&format!("{method_name} destination type")));
        }
        let type_name = element.scalar_name().expect("an integer");
        let mut function = super::super::names::qualified_name(["slice", method_name]);
        super::super::names::push_type_argument(&mut function, type_name);
        let parameter = |name: &str, value_type: Type| out::Place {
            name: name.into(),
            value_type,
            span: span(callee.item_meta.span),
        };
        self.core_methods.borrow_mut().insert(
            function.clone(),
            out::Function {
                sites: Vec::new(),
                name: function.clone(),
                return_type: pair,
                parameters: vec![parameter("s", slice), parameter("mid", Type::Usize)],
                body: vec![],
                mir: None,
                external: true,
                captures: 0,
                implements: None,
                instance_of: None,
                core_method: Some(core_method.into()),
                span: span(callee.item_meta.span),
            },
        );
        Ok(Some(function))
    }
}

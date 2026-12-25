//! The lexical names a file binds while it is parsed.
//!
//! Plain names are indexed by [`NameKind`]; names that carry data
//! (resource instances, C parameter types, struct and aggregate parameters,
//! arm binder types, facts) are maps beside them. Each kind keeps its own
//! index, so a block can set one kind aside and restore it in constant time.
//! A question about a name across kinds, such as whether anything visible
//! already binds it, is one query here. Every binding a block makes is
//! recorded in one undo log with what it replaced, so ending the block at its
//! [`NameScope`] mark undoes them all, newest first, without copying the
//! names of the blocks around it.

use super::*;

/// Targets retain an inverse index for exact written resource selectors.
/// Scope restoration uses the same insert/remove operations as binding.
#[derive(Clone, Debug, Default)]
pub(super) struct ResourceTargets {
    names: BTreeMap<String, ResourceClause>,
    calls: std::collections::HashMap<SyntaxTerm, BTreeSet<ResourceTargetKey>>,
    placeholders: BTreeSet<String>,
    hidden: std::collections::HashMap<ResourceClause, BTreeSet<crate::kernel::InstanceId>>,
    unnamed: BTreeMap<crate::kernel::InstanceId, ResourceClause>,
    /// In-scope instances, per resource, whose arguments came from the call
    /// that produced them. A selector by call syntax cannot match them.
    from_call: std::collections::HashMap<String, usize>,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum ResourceTargetKey {
    Named(String),
    Unnamed(crate::kernel::InstanceId),
}

impl std::ops::Deref for ResourceTargets {
    type Target = BTreeMap<String, ResourceClause>;
    fn deref(&self) -> &Self::Target {
        &self.names
    }
}

impl ResourceTargets {
    fn call(target: &ResourceClause) -> Option<SyntaxTerm> {
        let ResourceClause::Named { binding, resource } = target else {
            return None;
        };
        if binding.from_call {
            return None;
        }
        let ResourceClause::Declared {
            name,
            arguments,
            resource_type_arguments,
            resource_arguments,
            ..
        } = resource.as_ref()
        else {
            return None;
        };
        // Generic resource applications need their explicit type/resource
        // arguments too; an ordinary call cannot select them.
        if !resource_type_arguments.is_empty() || !resource_arguments.is_empty() {
            return None;
        }
        Some(SyntaxTerm::Call {
            name: name.clone(),
            arguments: arguments.clone().into(),
        })
    }

    pub(super) fn insert(
        &mut self,
        name: String,
        target: ResourceClause,
        selectable: bool,
    ) -> Option<(ResourceClause, bool)> {
        let previous = self.remove(&name);
        if selectable {
            if let Some(call) = Self::call(&target) {
                self.calls
                    .entry(call)
                    .or_default()
                    .insert(ResourceTargetKey::Named(name.clone()));
            }
        } else {
            self.placeholders.insert(name.clone());
        }
        if let Some(resource) = Self::from_call_resource(&target) {
            *self.from_call.entry(resource.to_owned()).or_default() += 1;
        }
        self.names.insert(name, target);
        previous
    }

    /// The resource of a target whose arguments came from its call.
    fn from_call_resource(target: &ResourceClause) -> Option<&str> {
        let ResourceClause::Named { binding, resource } = target else {
            return None;
        };
        match resource.as_ref() {
            ResourceClause::Declared { name, .. } if binding.from_call => Some(name),
            _ => None,
        }
    }

    /// Whether an in-scope instance of `resource` took its arguments from
    /// the call that produced it.
    pub(super) fn has_from_call(&self, resource: &str) -> bool {
        self.from_call.contains_key(resource)
    }

    pub(super) fn remove(&mut self, name: &str) -> Option<(ResourceClause, bool)> {
        let target = self.names.remove(name)?;
        let selectable = !self.placeholders.remove(name);
        if let Some(resource) = Self::from_call_resource(&target) {
            let count = self
                .from_call
                .get_mut(resource)
                .expect("counted from-call target");
            *count -= 1;
            if *count == 0 {
                self.from_call.remove(resource);
            }
        }
        if selectable && let Some(call) = Self::call(&target) {
            let names = self.calls.get_mut(&call).expect("indexed resource target");
            names.remove(&ResourceTargetKey::Named(name.to_owned()));
            if names.is_empty() {
                self.calls.remove(&call);
            }
        }
        Some((target, selectable))
    }

    fn insert_unnamed(
        &mut self,
        identity: crate::kernel::InstanceId,
        target: ResourceClause,
    ) -> Option<ResourceClause> {
        let previous = self.remove_unnamed(identity);
        let ResourceClause::Named { resource, .. } = &target else {
            unreachable!("unnamed target retains an instance identity");
        };
        if let Some(call) = Self::call(&target) {
            self.calls
                .entry(call)
                .or_default()
                .insert(ResourceTargetKey::Unnamed(identity));
        }
        self.hidden
            .entry(resource.as_ref().clone())
            .or_default()
            .insert(identity);
        self.unnamed.insert(identity, target);
        previous
    }

    fn remove_unnamed(&mut self, identity: crate::kernel::InstanceId) -> Option<ResourceClause> {
        let target = self.unnamed.remove(&identity)?;
        if let Some(call) = Self::call(&target) {
            let keys = self
                .calls
                .get_mut(&call)
                .expect("indexed unnamed resource target");
            keys.remove(&ResourceTargetKey::Unnamed(identity));
            if keys.is_empty() {
                self.calls.remove(&call);
            }
        }
        let ResourceClause::Named { resource, .. } = &target else {
            unreachable!("unnamed target retains an instance identity");
        };
        let identities = self
            .hidden
            .get_mut(resource.as_ref())
            .expect("indexed unnamed target");
        identities.remove(&identity);
        if identities.is_empty() {
            self.hidden.remove(resource.as_ref());
        }
        Some(target)
    }

    pub(super) fn select(&self, call: &SyntaxTerm) -> Result<Option<&ResourceClause>, ()> {
        crate::instrumentation::record_deterministic_work(1);
        let Some(names) = self.calls.get(call) else {
            return Ok(None);
        };
        if names.len() != 1 {
            return Err(());
        }
        Ok(match names.first().expect("nonempty selector bucket") {
            ResourceTargetKey::Named(name) => self.names.get(name),
            ResourceTargetKey::Unnamed(identity) => self.unnamed.get(identity),
        })
    }

    pub(super) fn insert_contract_input(&mut self, target: &ResourceClause) {
        let ResourceClause::Named { binding, .. } = target else {
            return;
        };
        if binding.unnamed {
            if let Some(identity) = binding.identity.instance() {
                self.insert_unnamed(identity, target.clone());
            }
        } else {
            self.insert(binding.name.clone(), target.clone(), true);
        }
    }

    /// The unambiguous call spellings of unnamed inputs, indexed for raising.
    pub(super) fn unnamed_call_spellings(&self) -> BTreeMap<crate::kernel::InstanceId, String> {
        self.unnamed
            .iter()
            .filter_map(|(&identity, target)| {
                let ResourceClause::Named { binding, .. } = target else {
                    unreachable!("unnamed targets have an identity");
                };
                let call = Self::call(target)?;
                self.select(&call).ok().flatten()?;
                Some((identity, binding.name.clone()))
            })
            .collect()
    }

    pub(super) fn hidden(&self, target: &ResourceClause) -> Option<&ResourceClause> {
        crate::instrumentation::record_deterministic_work(1);
        let name = self.hidden.get(target)?.first()?;
        self.unnamed.get(name)
    }
}

/// A point in the name table's undo log; ending it undoes what came after.
#[derive(Clone, Copy, Debug)]
#[must_use = "a name scope is ended with `NameTable::end`"]
pub(super) struct NameScope(usize);

/// A binding a block changed, put back when the block ends.
#[derive(Clone, Debug)]
pub(super) enum ShadowRestore {
    /// A fact name: its previous proposition, or none when `have` bound it
    /// fresh and its block's end ends it.
    Fact {
        name: String,
        previous: Option<SyntaxProposition>,
    },
    /// A resource instance a proof binder of a value with the same spelling
    /// hid.
    Resource {
        name: String,
        binding: (crate::kernel::ResourceBinder, String),
        target: Option<(ResourceClause, bool)>,
    },
    /// Whether `name` had a binding of `kind` before a binder changed it.
    Name {
        kind: NameKind,
        name: String,
        was_bound: bool,
    },
    /// The outer datatype parameter a nearer binder of its name hid.
    AlgebraicParameter {
        name: String,
        parameter: (AlgebraicTypeApplication, usize),
    },
    /// The bare resource field a nearer binder of its name hid.
    ResourceField {
        name: String,
        field: ResourceFieldAccess,
    },
    /// The declared type a scoped binder replaced.
    SpecType {
        name: String,
        previous: Option<InterfaceType>,
    },
    ArmType {
        name: String,
        previous: Option<AlgebraicFieldType>,
    },
    /// The resource instance `name` named before a binder bound it.
    InstanceBinding {
        name: String,
        previous: Option<(crate::kernel::ResourceBinder, String)>,
    },
    /// The target `name` held before a binder gave it one.
    InstanceTarget {
        name: String,
        previous: Option<(ResourceClause, bool)>,
    },
    UnnamedInstanceTarget {
        identity: crate::kernel::InstanceId,
        previous: Option<ResourceClause>,
    },
    /// The point `name` named before `let name = <point>;` rebound it.
    PointAlias {
        name: String,
        previous: Option<crate::surface::ProgramPointRef>,
    },
    /// The hidden parent field `child.field` read before a body bound it.
    HiddenChildField {
        key: (String, String),
        previous: Option<ResourceFieldAccess>,
    },
    OpenedCompositeCall(SyntaxTerm),
}

/// A kind of lexical binding the parser tracks by name.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum NameKind {
    /// A proof binder in the current proof block: an `obtain` variable, an
    /// unfold witness or field output.
    ProofBinder,
    /// A name a contract expression reads as a value: a C parameter or local
    /// in scope, a pattern binder, an `obtain` variable of C or algebraic type.
    ContractBinding,
    /// A theorem or contract parameter of `Integer` type.
    IntegerParameter,
    /// A `let` or binder of `Integer` type.
    IntegerLet,
    /// Any parameter of the theorem being parsed.
    TheoremParameter,
    /// A C++ or Rust reference parameter, which names what it refers to.
    ReferenceParameter,
    /// `result`, where the function returns a C++ reference: it names what
    /// the reference refers to.
    ReferenceResult,
    /// A declaration's type parameter.
    TypeParameter,
    /// A local callable introduced by `let name = induct(parameter)`.
    InductionHypothesis,
}

const KINDS: usize = 9;

impl NameKind {
    /// The kinds that bind a value a proposition can read by name, which a
    /// `have` fact name may not take.
    pub(super) const BOUND: &'static [NameKind] = &[
        NameKind::ProofBinder,
        NameKind::ContractBinding,
        NameKind::IntegerParameter,
        NameKind::IntegerLet,
        NameKind::TheoremParameter,
    ];
    /// A C or pure value a contract expression reads by name.
    pub(super) const VALUES: &'static [NameKind] = &[
        NameKind::ContractBinding,
        NameKind::IntegerParameter,
        NameKind::IntegerLet,
    ];
    /// An `Integer` parameter or `let`.
    pub(super) const INTEGERS: &'static [NameKind] =
        &[NameKind::IntegerParameter, NameKind::IntegerLet];
}

impl NameKind {
    fn index(self) -> usize {
        match self {
            NameKind::ProofBinder => 0,
            NameKind::ContractBinding => 1,
            NameKind::IntegerParameter => 2,
            NameKind::IntegerLet => 3,
            NameKind::TheoremParameter => 4,
            NameKind::ReferenceParameter => 5,
            NameKind::TypeParameter => 6,
            NameKind::InductionHypothesis => 7,
            NameKind::ReferenceResult => 8,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub(super) struct NameTable {
    names: [BTreeSet<String>; KINDS],
    pub(super) resource_bindings: BTreeMap<String, (crate::kernel::ResourceBinder, String)>,
    pub(super) resource_fields: BTreeMap<String, ResourceFieldAccess>,
    pub(super) resource_targets: ResourceTargets,
    opened_composite_calls: std::collections::HashSet<SyntaxTerm>,
    /// In a resource that declares no fields and names a child: the hidden
    /// parent field that holds each `child.field`.
    pub(super) hidden_child_fields: BTreeMap<(String, String), ResourceFieldAccess>,
    pub(super) spec_types: BinderMap<InterfaceType>,
    pub(super) program_parameter_types: BinderMap<InterfaceType>,
    /// The struct each `void *` parameter has been cast to so far.
    pub(super) parameter_struct_casts: BTreeMap<String, String>,
    pub(super) object_declarations: BTreeMap<String, StorageDeclaration>,
    /// The visible `_Bool` globals.
    pub(super) boolean_objects: BTreeSet<String>,
    pub(super) algebraic_params: BTreeMap<String, (AlgebraicTypeApplication, usize)>,
    /// The C names (parameters, locals and file-scope objects) visible to the
    /// C function block being parsed. `true` and `false` are specification
    /// literals unless one of these names spells them.
    pub(super) program_object_names: Option<std::sync::Arc<BTreeSet<String>>>,
    /// The constructor bindings of the match arm currently being parsed, with
    /// their declared types for member lookup and diagnostics.
    pub(super) arm_binding_types: BTreeMap<String, AlgebraicFieldType>,
    /// The facts `have name: P` named, visible from the `have` to the end
    /// of its block. The parser needs their binder shapes for `obtain`.
    /// A citation keeps the name and the checker supplies its meaning.
    pub(super) fact_names: BTreeMap<String, SyntaxProposition>,
    /// What each scoped binding replaced, undone when its block ends.
    pub(super) undo: Vec<ShadowRestore>,
    pub(super) ended_fact_names: BTreeSet<String>,
    /// Resource instance names whose binding block has ended, so naming one
    /// is refused by name rather than as an unknown instance. Each keeps the
    /// identity and resource of its last ended binding, which
    /// `at(point, name.field)` resolves at the point
    /// (`docs/reference/language/index.md`), or `None` when ended bindings
    /// of the name were of different resources.
    pub(super) ended_instance_names:
        BTreeMap<String, Option<(crate::kernel::ResourceBinder, String)>>,
    /// Names whose `have` proof is being parsed, and names whose block has
    /// ended inside the current proof, so citing one is refused by name
    /// rather than read as an unbound variable.
    pub(super) fact_names_being_proved: BTreeSet<String>,
    /// The program points `let name = <point>;` names, visible to the end
    /// of its block. `at(name, ...)` reads the point, as if written there.
    pub(super) point_aliases: BTreeMap<String, crate::surface::ProgramPointRef>,
    /// Point names whose block has ended, so a later `at(name, ...)` is
    /// refused as out of scope.
    pub(super) ended_point_aliases: BTreeSet<String>,
}

impl NameTable {
    pub(super) fn contains(&self, kind: NameKind, name: &str) -> bool {
        self.names[kind.index()].contains(name)
    }

    /// Whether `name` has a binding of any of `kinds`.
    pub(super) fn contains_any(&self, kinds: &[NameKind], name: &str) -> bool {
        kinds.iter().any(|kind| self.contains(*kind, name))
    }

    pub(super) fn insert(&mut self, kind: NameKind, name: String) -> bool {
        self.names[kind.index()].insert(name)
    }

    pub(super) fn remove(&mut self, kind: NameKind, name: &str) -> bool {
        self.names[kind.index()].remove(name)
    }

    #[cfg(test)]
    pub(super) fn is_empty(&self, kind: NameKind) -> bool {
        self.names[kind.index()].is_empty()
    }

    /// Whether `name` is a C parameter or a C object of the function block
    /// being parsed.
    pub(super) fn is_program_variable(&self, name: &str) -> bool {
        self.program_parameter_types.contains_key(name)
            || self
                .program_object_names
                .as_ref()
                .is_some_and(|names| names.contains(name))
    }

    /// Whether anything visible binds `name` as a value a proposition can
    /// read: a parameter, a C variable, a contract or proof binding, a
    /// resource instance or a match-arm binder.
    pub(super) fn is_bound(&self, name: &str) -> bool {
        self.contains_any(NameKind::BOUND, name)
            || self.resource_bindings.contains_key(name)
            || self.arm_binding_types.contains_key(name)
            || self.is_program_variable(name)
    }

    /// Sets `kind`'s bindings aside, leaving none, for a block to restore.
    pub(super) fn take(&mut self, kind: NameKind) -> BTreeSet<String> {
        std::mem::take(&mut self.names[kind.index()])
    }

    /// Replaces `kind`'s bindings, returning the previous ones.
    pub(super) fn replace(&mut self, kind: NameKind, names: BTreeSet<String>) -> BTreeSet<String> {
        std::mem::replace(&mut self.names[kind.index()], names)
    }

    /// The mark of the current point, for [`Self::end`].
    pub(super) fn scope(&self) -> NameScope {
        NameScope(self.undo.len())
    }

    /// Gives or takes `name`'s binding of `kind` until the open scope ends.
    pub(super) fn set_scoped(
        &mut self,
        kind: NameKind,
        name: &(impl binders::BinderKey + ?Sized),
        bound: bool,
    ) {
        let Some(binders::BinderKeyRef::Written(name)) = name.binder_key() else {
            return;
        };
        let was_bound = if bound {
            !self.insert(kind, name.to_string())
        } else {
            self.remove(kind, name)
        };
        self.undo.push(ShadowRestore::Name {
            kind,
            name: name.to_string(),
            was_bound,
        });
    }

    /// Names `point` as `name` until the open scope ends.
    pub(super) fn bind_point_alias(
        &mut self,
        name: String,
        point: crate::surface::ProgramPointRef,
    ) {
        let previous = self.point_aliases.insert(name.clone(), point);
        self.ended_point_aliases.remove(&name);
        self.undo.push(ShadowRestore::PointAlias { name, previous });
    }

    /// Keep outer constructor bindings visible inside a nested match.
    pub(super) fn bind_arm_type(&mut self, name: String, ty: AlgebraicFieldType) {
        let previous = self.arm_binding_types.insert(name.clone(), ty);
        self.undo.push(ShadowRestore::ArmType { name, previous });
    }

    /// Give a scoped binder its declared type until the scope ends.
    pub(super) fn set_scoped_spec_type(
        &mut self,
        name: &(impl binders::BinderKey + ?Sized),
        ty: Option<InterfaceType>,
    ) {
        let Some(binders::BinderKeyRef::Written(name)) = name.binder_key() else {
            return;
        };
        let previous = match ty {
            Some(ty) => self.spec_types.insert(name.to_string(), ty),
            None => self.spec_types.remove(name),
        };
        self.undo.push(ShadowRestore::SpecType {
            name: name.to_string(),
            previous,
        });
    }

    /// Binds `name` to a resource instance until the open scope ends.
    pub(super) fn bind_instance(
        &mut self,
        name: String,
        binding: (crate::kernel::ResourceBinder, String),
    ) {
        self.ended_instance_names.remove(&name);
        let previous = self.resource_bindings.insert(name.clone(), binding);
        self.undo
            .push(ShadowRestore::InstanceBinding { name, previous });
    }

    /// Gives instance `name` its target until the open scope ends.
    pub(super) fn set_unnamed_instance_target(
        &mut self,
        identity: crate::kernel::InstanceId,
        target: ResourceClause,
    ) {
        let previous = self.resource_targets.insert_unnamed(identity, target);
        self.undo
            .push(ShadowRestore::UnnamedInstanceTarget { identity, previous });
    }

    pub(super) fn set_instance_target(&mut self, name: String, target: ResourceClause) {
        let previous = self.resource_targets.insert(name.clone(), target, true);
        self.undo
            .push(ShadowRestore::InstanceTarget { name, previous });
    }

    /// An unfolded child's parser target retains the parent's clause only
    /// as a placeholder. It must not also select that parent by call syntax.
    pub(super) fn set_child_instance_target(&mut self, name: String, target: ResourceClause) {
        let previous = self.resource_targets.insert(name.clone(), target, false);
        self.undo
            .push(ShadowRestore::InstanceTarget { name, previous });
    }

    /// A bare unfold can give the selected composite's witnesses a scoped
    /// name by the same written resource application.
    pub(super) fn open_composite_call(&mut self, call: SyntaxTerm) {
        if self.opened_composite_calls.insert(call.clone()) {
            self.undo.push(ShadowRestore::OpenedCompositeCall(call));
        }
    }

    pub(super) fn has_opened_composite_call(&self, call: &SyntaxTerm) -> bool {
        self.opened_composite_calls.contains(call)
    }

    /// Reads `child.field` as the hidden parent field `field` until the
    /// open scope ends.
    pub(super) fn bind_hidden_child_field(
        &mut self,
        key: (String, String),
        field: ResourceFieldAccess,
    ) {
        let previous = self.hidden_child_fields.insert(key.clone(), field);
        self.undo
            .push(ShadowRestore::HiddenChildField { key, previous });
    }

    /// Hides what a specification binder of `name` shadows until the open
    /// scope ends: the enclosing resource's bare field, and the enclosing
    /// declaration's datatype or reference parameter or reference result. A bare name reads those
    /// from their own maps, so a binder that left them there would not bind
    /// its uses.
    pub(super) fn shadow_outer_value(&mut self, name: &(impl binders::BinderKey + ?Sized)) {
        let Some(binders::BinderKeyRef::Written(name)) = name.binder_key() else {
            return;
        };
        if let Some(field) = self.resource_fields.remove(name) {
            self.undo.push(ShadowRestore::ResourceField {
                name: name.to_string(),
                field,
            });
        }
        if let Some(parameter) = self.algebraic_params.remove(name) {
            self.undo.push(ShadowRestore::AlgebraicParameter {
                name: name.to_string(),
                parameter,
            });
        }
        for kind in [NameKind::ReferenceParameter, NameKind::ReferenceResult] {
            if self.contains(kind, name) {
                self.set_scoped(kind, name, false);
            }
        }
    }

    /// Ends a declaration's scope. Its instance names were the
    /// declaration's, not a proof block's, so none is later refused as one
    /// whose block ended.
    pub(super) fn end_declaration(&mut self, scope: NameScope) {
        let ended = std::mem::take(&mut self.ended_instance_names);
        self.end(scope);
        self.ended_instance_names = ended;
    }

    /// Ends every binding made since `scope`, newest first, putting back
    /// what each replaced. A fact name `have` bound fresh is ended.
    pub(super) fn end(&mut self, scope: NameScope) {
        while self.undo.len() > scope.0 {
            match self.undo.pop().expect("a binding above the scope") {
                ShadowRestore::Fact {
                    name,
                    previous: Some(proposition),
                } => {
                    self.fact_names.insert(name, proposition);
                }
                ShadowRestore::Fact {
                    name,
                    previous: None,
                } => {
                    self.fact_names.remove(&name);
                    self.ended_fact_names.insert(name);
                }
                ShadowRestore::Resource {
                    name,
                    binding,
                    target,
                } => {
                    if let Some((target, selectable)) = target {
                        self.resource_targets
                            .insert(name.clone(), target, selectable);
                    }
                    self.resource_bindings.insert(name, binding);
                }
                ShadowRestore::Name {
                    kind,
                    name,
                    was_bound,
                } => {
                    if was_bound {
                        self.insert(kind, name);
                    } else {
                        self.remove(kind, &name);
                    }
                }
                ShadowRestore::AlgebraicParameter { name, parameter } => {
                    self.algebraic_params.insert(name, parameter);
                }
                ShadowRestore::ResourceField { name, field } => {
                    self.resource_fields.insert(name, field);
                }
                ShadowRestore::InstanceBinding { name, previous } => match previous {
                    Some(binding) => {
                        self.resource_bindings.insert(name, binding);
                    }
                    None => {
                        let ended = self.resource_bindings.remove(&name);
                        let resource =
                            |binding: &Option<(crate::kernel::ResourceBinder, String)>| {
                                binding.as_ref().map(|(_, resource)| resource.clone())
                            };
                        let kept = match self.ended_instance_names.get(&name) {
                            Some(earlier) if resource(earlier) != resource(&ended) => None,
                            _ => ended,
                        };
                        self.ended_instance_names.insert(name, kept);
                    }
                },
                ShadowRestore::InstanceTarget { name, previous } => match previous {
                    Some((target, selectable)) => {
                        self.resource_targets.insert(name, target, selectable);
                    }
                    None => {
                        self.resource_targets.remove(&name);
                    }
                },
                ShadowRestore::UnnamedInstanceTarget { identity, previous } => match previous {
                    Some(target) => {
                        self.resource_targets.insert_unnamed(identity, target);
                    }
                    None => {
                        self.resource_targets.remove_unnamed(identity);
                    }
                },
                ShadowRestore::PointAlias { name, previous } => match previous {
                    Some(point) => {
                        self.point_aliases.insert(name, point);
                    }
                    None => {
                        self.point_aliases.remove(&name);
                        self.ended_point_aliases.insert(name);
                    }
                },
                ShadowRestore::HiddenChildField { key, previous } => match previous {
                    Some(field) => {
                        self.hidden_child_fields.insert(key, field);
                    }
                    None => {
                        self.hidden_child_fields.remove(&key);
                    }
                },
                ShadowRestore::OpenedCompositeCall(call) => {
                    self.opened_composite_calls.remove(&call);
                }
                ShadowRestore::ArmType { name, previous } => match previous {
                    Some(ty) => {
                        self.arm_binding_types.insert(name, ty);
                    }
                    None => {
                        self.arm_binding_types.remove(&name);
                    }
                },
                ShadowRestore::SpecType { name, previous } => match previous {
                    Some(layout) => {
                        self.spec_types.insert(name, layout);
                    }
                    None => {
                        self.spec_types.remove(&name);
                    }
                },
            }
        }
    }

    /// Hides the fact, and for a binder of a value the resource instance,
    /// that `name` names, until the block that binds it
    /// ends. `let name = intro()` uses
    /// this directly: an introduced binder may hide a C parameter, which
    /// `outer.name` still reaches.
    pub(super) fn hide_for_proof_binder(
        &mut self,
        name: &(impl binders::BinderKey + ?Sized),
        resource: bool,
    ) {
        self.shadow_outer_value(name);
        let Some(binders::BinderKeyRef::Written(name)) = name.binder_key() else {
            return;
        };
        if let Some(previous) = self.fact_names.remove(name) {
            self.undo.push(ShadowRestore::Fact {
                name: name.to_string(),
                previous: Some(previous),
            });
        }
        if !resource && let Some(binding) = self.resource_bindings.remove(name) {
            let target = self.resource_targets.remove(name);
            self.undo.push(ShadowRestore::Resource {
                name: name.to_string(),
                binding,
                target,
            });
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/parser/name_table/tests.rs");
}

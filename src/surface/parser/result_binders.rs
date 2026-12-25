//! A quantifier, `let`, match arm, fold or lambda that binds the name
//! `result` hides the function's result for its body.
//!
//! Lowering replaces the written name `result` by the function's result
//! wherever a contract has one. The binder takes an identity of its own when
//! its scope closes, so that no later pass can read one as the other.
use super::*;
use crate::surface::lowering::{substitute_click_proposition, substitute_contract_expression};

/// What a binder's scope holds.
pub(super) trait BinderBody: Sized {
    fn rename_result(self, fresh: &SurfaceBinder) -> Result<Self, String>;
}

impl BinderBody for SyntaxProposition {
    fn rename_result(self, fresh: &SurfaceBinder) -> Result<Self, String> {
        substitute_click_proposition(&self, &result_renamed_to(fresh))
    }
}

impl BinderBody for SyntaxTerm {
    fn rename_result(self, fresh: &SurfaceBinder) -> Result<Self, String> {
        substitute_contract_expression(&self, &result_renamed_to(fresh))
    }
}

fn result_renamed_to(fresh: &SurfaceBinder) -> BTreeMap<String, SyntaxTerm> {
    BTreeMap::from([("result".to_string(), fresh.reference())])
}

impl Parser {
    /// Close the scope `binders` open over `body`: one spelled `result`
    /// becomes an identity of its own there. Returns the written spelling of
    /// a renamed binder.
    pub(super) fn close_result_binder<'b, B: BinderBody>(
        &self,
        binders: impl IntoIterator<Item = &'b mut SurfaceBinder>,
        body: B,
    ) -> Result<(Option<String>, B), ClickError> {
        // Two binders of one list share the spelling, and its uses are the
        // later one's.
        let mut fresh = None;
        for binder in binders {
            if *binder == "result" {
                let identity = SurfaceBinder::fresh();
                *binder = identity.clone();
                fresh = Some(identity);
            }
        }
        match fresh {
            None => Ok((None, body)),
            Some(fresh) => Ok((
                Some("result".to_string()),
                body.rename_result(&fresh)
                    .map_err(|message| self.error(message))?,
            )),
        }
    }
}

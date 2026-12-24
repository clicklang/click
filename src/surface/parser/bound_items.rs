use super::*;

impl Parser {
    pub(super) fn parse_bound(&mut self, catalog: &mut bounds::Catalog) -> Result<(), ClickError> {
        self.expect_ident_spelling("bound")?;
        let name = self.expect_ident("bound name")?;
        self.expect(Token::LessThan)?;
        let parameter = self.expect_ident("bound type parameter")?;
        self.expect(Token::GreaterThan)?;
        let mut parents = TypeBound::new();
        if self.peek_ident() == Some("extends") {
            self.position += 1;
            loop {
                let parent = self.expect_ident("parent bound")?;
                if !parents.insert(parent.clone()) {
                    return Err(self.error(format!("duplicate parent `{parent}` of `{name}`")));
                }
                self.expect(Token::LessThan)?;
                self.expect_ident_spelling(&parameter)?;
                self.expect(Token::GreaterThan)?;
                if self.peek() != Some(&Token::Comma) {
                    break;
                }
                self.position += 1;
            }
        }
        self.expect(Token::LBrace)?;
        self.expect(Token::RBrace)?;
        catalog.declare(name, bounds::Bound { parameter, parents })
    }

    pub(super) fn parse_instance(
        &mut self,
        catalog: &mut bounds::Catalog,
    ) -> Result<(), ClickError> {
        let at = self.here();
        self.expect_ident_spelling("instance")?;
        let name = self.expect_ident("instance bound")?;
        if self.peek() != Some(&Token::LessThan) {
            return Err(self.error("expected a concrete type in `instance Bound<Type>`"));
        }
        let mut types = self.parse_type_arguments(true)?;
        if types.len() != 1 {
            return Err(self.error("a bound takes one concrete type argument"));
        }
        self.expect(Token::LBrace)?;
        self.expect(Token::RBrace)?;
        catalog.insert(
            name,
            bounds::Instance {
                ty: types.pop().unwrap(),
                at,
            },
        )
    }
}

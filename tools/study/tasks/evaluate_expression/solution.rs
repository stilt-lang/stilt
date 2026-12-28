use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Expression {
    Number { value: i64 },
    Variable { name: String },
    Negate { inner: Box<Expression> },
    Add { left: Box<Expression>, right: Box<Expression> },
    Multiply { left: Box<Expression>, right: Box<Expression> },
}

pub fn evaluate(expression: &Expression, values: &HashMap<String, i64>) -> Result<i64, String> {
    Ok(match expression {
        Expression::Number { value } => *value,
        Expression::Variable { name } => {
            *values.get(name).ok_or_else(|| format!("unknown variable: {name}"))?
        }
        Expression::Negate { inner } => -evaluate(inner, values)?,
        Expression::Add { left, right } => evaluate(left, values)? + evaluate(right, values)?,
        Expression::Multiply { left, right } => evaluate(left, values)? * evaluate(right, values)?,
    })
}

#[derive(Debug, Clone)]
pub struct Program {
    pub types: Vec<TypeDecl>,
    pub functions: Vec<Function>,
    pub tables: Vec<Table>,
    pub queries: Vec<QueryDecl>,
    pub coordinators: Vec<Coordinator>,
    pub streams: Vec<StreamDecl>,
    pub collections: Vec<CollectionDecl>,
    pub transactions: Vec<MultiTransition>,
    pub routes: Vec<Route>,
    pub clients: Vec<HttpClient>,
    pub queues: Vec<Queue>,
    pub jobs: Vec<Job>,
    pub stores: Vec<ObjectStore>,
    pub evolutions: Vec<Evolution>,
    pub retentions: Vec<Retention>,
    pub crypto: Vec<CryptoDecl>,
}
#[derive(Debug, Clone)]
pub struct CryptoDecl {
    pub name: String,
    pub roles: Vec<i64>,
    pub params: Vec<Field>,
    pub result: String,
    pub body: CryptoExpr,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct CryptoExpr {
    pub op: String,
    pub args: Vec<CryptoExpr>,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct Route {
    pub name: String,
    pub table: String,
    pub transition: Option<String>,
    pub method: String,
    pub version: u32,
    pub format: String,
    pub body_limit: usize,
    pub query: Vec<Field>,
    pub headers: Vec<Field>,
    pub stream: bool,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct StreamDecl {
    pub name: String,
    pub capacity: usize,
    pub steps: Vec<StreamStep>,
    pub line: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StreamStepKind {
    Borrow,
    Release,
    Move,
    Finish,
    Cancel,
    Close,
}

#[derive(Debug, Clone)]
pub struct StreamStep {
    pub kind: StreamStepKind,
    pub line: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CollectionKind {
    Seq,
    Set,
    Map,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CollectionOp {
    Add,
    Remove,
    Find,
    Filter,
    SortAsc,
    SortDesc,
    Group,
    Join,
    Fold,
}

#[derive(Debug, Clone)]
pub struct CollectionDecl {
    pub name: String,
    pub kind: CollectionKind,
    pub key: String,
    pub value: Option<String>,
    pub capacity: usize,
    pub op: CollectionOp,
    pub args: Vec<i64>,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct QueryDecl {
    pub name: String,
    pub table: String,
    pub join: Option<String>,
    pub filters: Vec<String>,
    pub project: Vec<String>,
    pub order: Vec<String>,
    pub limit: usize,
    pub cardinality: QueryCardinality,
    pub aggregate: Option<QueryAggregate>,
    pub line: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QueryCardinality {
    Many,
    Optional,
    One,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QueryAggregate {
    Count,
    Sum(String),
}

#[derive(Debug, Clone)]
pub struct RowParticipant {
    pub name: String,
    pub table: String,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct MultiTransition {
    pub name: String,
    pub keyed: bool,
    pub rows: Vec<RowParticipant>,
    pub params: Vec<Field>,
    pub requires: Vec<NamedExpr>,
    pub preserves: Vec<NamedExpr>,
    pub ensures: Vec<NamedExpr>,
    pub assignments: Vec<MultiAssignment>,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct MultiAssignment {
    pub row: String,
    pub field: String,
    pub value: Expr,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct Queue {
    pub name: String,
    pub message: String,
    pub version: i64,
    pub attempts: i64,
    pub table: String,
    pub effect: String,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct Job {
    pub name: String,
    pub checkpoint: String,
    pub attempts: i64,
    pub period_ms: Option<i64>,
    pub table: String,
    pub effect: String,
    pub compensate: Option<String>,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct ObjectStore {
    pub name: String,
    pub max_bytes: i64,
    pub quota_bytes: i64,
    pub read_roles: Vec<i64>,
    pub write_roles: Vec<i64>,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct HttpClient {
    pub name: String,
    pub host: String,
    pub port: u16,
    pub timeout_ms: u64,
    pub tls: bool,
    pub path: String,
    pub method: String,
    pub readiness_path: Option<String>,
    pub request: Vec<Field>,
    pub response: Vec<Field>,
    pub allowed_roles: Vec<i64>,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct Evolution {
    pub table: String,
    pub previous: Vec<Field>,
    pub previous_owner: Option<String>,
    pub previous_tenant: Option<String>,
    pub previous_policies: Vec<AccessRule>,
    pub previous_uniques: Vec<Vec<String>>,
    pub previous_indexes: Vec<Vec<String>>,
    pub previous_foreign_keys: Vec<ForeignKey>,
    pub previous_version: Option<i64>,
    pub mappings: Vec<MigrationMapping>,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct MigrationMapping {
    pub target: String,
    pub source: String,
    pub cases: Option<Vec<(String, String)>>,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct Retention {
    pub table: String,
    pub expires: String,
    pub hold: String,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct Coordinator {
    pub name: String,
    pub allowed_roles: Vec<i64>,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct TypeDecl {
    pub name: String,
    pub shape: TypeShape,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub enum TypeShape {
    Range {
        min: i64,
        max: i64,
    },
    Decimal {
        scale: u8,
        min: i64,
        max: i64,
    },
    BigInt {
        bits: usize,
    },
    Text {
        max_bytes: usize,
    },
    Bytes {
        max_bytes: usize,
    },
    Secret {
        max_bytes: usize,
    },
    Enum(Vec<String>),
    Option(String),
    Result {
        ok: String,
        err: String,
    },
    Record {
        fields: Vec<Field>,
        invariants: Vec<NamedExpr>,
    },
    Collection {
        kind: CollectionKind,
        key: String,
        value: Option<String>,
        capacity: usize,
    },

    Variant(Vec<VariantCase>),
}

#[derive(Debug, Clone)]
pub struct VariantCase {
    pub name: String,
    pub payload: Option<String>,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct Field {
    pub name: String,
    pub ty: String,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct Function {
    pub name: String,
    pub params: Vec<Field>,
    pub result: String,
    pub requires: Vec<NamedExpr>,
    pub ensures: Vec<NamedExpr>,
    pub body: Expr,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct Table {
    pub name: String,
    pub fields: Vec<Field>,
    pub owner: Option<String>,
    pub tenant: Option<String>,
    pub policies: Vec<AccessRule>,
    pub version: Option<i64>,
    pub uniques: Vec<Vec<String>>,
    pub indexes: Vec<Vec<String>>,
    pub foreign_keys: Vec<ForeignKey>,
    pub audit: bool,
    pub observe: bool,
    pub invariants: Vec<NamedExpr>,
    pub transitions: Vec<Transition>,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct ForeignKey {
    pub fields: Vec<String>,
    pub target: String,
    pub target_fields: Vec<String>,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct AccessRule {
    pub action: String,
    pub role: i64,
    pub attribute: Option<(String, i64)>,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct NamedExpr {
    pub name: String,
    pub expr: Expr,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct Transition {
    pub fence: Option<String>,
    pub name: String,
    pub keyed: bool,
    pub params: Vec<Field>,
    pub requires: Vec<NamedExpr>,
    pub ensures: Vec<NamedExpr>,
    pub assignments: Vec<Assignment>,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct Assignment {
    pub field: String,
    pub value: Expr,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    Int(i64),
    Bool(bool),
    Var(String), // parameter name or exactly "row.FIELD"
    Variant {
        ty: String,
        case: String,
        payload: Option<Box<Expr>>,
    },
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Record {
        ty: String,
        fields: Vec<(String, Expr)>,
    },
    Member {
        value: Box<Expr>,
        field: String,
    },
    Convert {
        ty: String,
        value: Box<Expr>,
        narrowing: bool,
    },
    Decimal {
        ty: String,
        negative: bool,
        integral: i128,
        fractional: String,
    },
    BigInt {
        ty: String,
        decimal: String,
    },
    Rescale {
        ty: String,
        value: Box<Expr>,
    },
    Round {
        ty: String,
        value: Box<Expr>,
    },
    Multiply {
        ty: String,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Divide {
        ty: String,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Text {
        ty: String,
        value: String,
    },
    Bytes {
        ty: String,
        value: Vec<u8>,
    },
    Collection {
        ty: String,
        items: Vec<(Expr, Option<Expr>)>,
    },
    CollectionOp {
        op: CollectionOp,
        result: Option<String>,
        source: Box<Expr>,
        other: Option<Box<Expr>>,
        args: Vec<Expr>,
    },

    Length {
        ty: String,
        value: Box<Expr>,
    },
    Binary {
        op: BinaryOp,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Call {
        name: String,
        args: Vec<Expr>,
    },
    If {
        condition: Box<Expr>,
        yes: Box<Expr>,
        no: Box<Expr>,
    },
    Match {
        value: Box<Expr>,
        arms: Vec<MatchArm>,
    },
}

#[derive(Debug, Clone)]
pub struct MatchArm {
    pub ty: String,
    pub case: String,
    pub binding: Option<String>,
    pub value: Expr,
    pub line: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
    And,
    Or,
}

pub fn decimal_raw(negative: bool, integral: i128, fractional: &str, scale: u8) -> Result<i64, String> {
    if fractional.len() > usize::from(scale) {
        return Err(format!(
            "decimal precision loss: {} fractional digits exceed scale {scale}",
            fractional.len()
        ));
    }
    let factor = 10_i128.pow(u32::from(scale));
    let fraction = if fractional.is_empty() {
        0
    } else {
        fractional
            .parse::<i128>()
            .map_err(|_| "invalid decimal fraction".to_owned())?
    };
    let fractional_factor = 10_i128.pow(u32::from(scale) - fractional.len() as u32);
    let magnitude = integral
        .checked_mul(factor)
        .and_then(|n| n.checked_add(fraction * fractional_factor))
        .ok_or_else(|| "decimal literal exceeds scaled i64 range".to_owned())?;
    i64::try_from(if negative { -magnitude } else { magnitude })
        .map_err(|_| "decimal literal exceeds scaled i64 range".to_owned())
}

// Native values share the declared 64 KiB single-value/resource envelope with
// the closed HTTP body profile. Larger unbounded integers need a different
// allocation/solver contract; this is not arbitrary-precision acceptance.
pub const MAX_NATIVE_VALUE_BYTES: usize = 64 * 1024;

pub fn bigint_limbs(bits: usize, text: &str) -> Result<(bool, Vec<u64>), String> {
    let (minus, digits) = text.strip_prefix('-').map_or((false, text), |digits| (true, digits));
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err("big integer literal requires signed decimal digits".to_owned());
    }
    if bits == 0 || bits.div_ceil(8) > MAX_NATIVE_VALUE_BYTES || digits.len() > bits.saturating_mul(4).saturating_add(1)
    {
        return Err("big integer literal exceeds declared native value budget".to_owned());
    }
    let count = bits.div_ceil(64);
    let mut limbs = Vec::new();
    limbs
        .try_reserve_exact(count)
        .map_err(|_| "allocating compiler big integer literal".to_owned())?;
    limbs.resize(count, 0u64);
    for digit in digits.bytes() {
        let mut carry = u128::from(digit - b'0');
        for limb in &mut limbs {
            let next = (*limb as u128) * 10 + carry;
            *limb = next as u64;
            carry = next >> 64;
        }
        if carry != 0 {
            return Err("big integer literal exceeds declared bit width".to_owned());
        }
    }
    let top = bits % 64;
    if top != 0 && (limbs[count - 1] >> top) != 0 {
        return Err("big integer literal exceeds declared bit width".to_owned());
    }
    let negative = minus && limbs.iter().any(|limb| *limb != 0);
    Ok((negative, limbs))
}

pub fn bigint_max(bits: usize) -> String {
    let mut digits = vec![1u8];
    for _ in 0..bits {
        let mut carry = 0u8;
        for digit in &mut digits {
            let next = *digit * 2 + carry;
            *digit = next % 10;
            carry = next / 10;
        }
        if carry != 0 {
            digits.push(carry);
        }
    }
    let mut index = 0;
    while digits[index] == 0 {
        digits[index] = 9;
        index += 1;
    }
    digits[index] -= 1;
    digits.iter().rev().map(|digit| char::from(b'0' + *digit)).collect()
}

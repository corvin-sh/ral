use std::collections::HashSet;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Int,
    Bool,
    Bytes,
    Process,
    Seq(Box<Ty>),
    Option(Box<Ty>),
    Result(Box<Ty>, Box<Ty>),
    Named(String),
}
/// Cases of a variant: case name and optional payload type.
pub type VariantCases = Vec<(String, Option<Ty>)>;
#[derive(Clone, Debug)]
pub struct Module {
    pub name: String,
    pub imports: Vec<String>,
    pub public_types: HashSet<String>,
    pub records: Vec<(String, Vec<(String, Ty)>)>,
    pub variants: Vec<(String, VariantCases)>,
    pub functions: Vec<Function>,
}
#[derive(Clone, Debug)]
pub struct Function {
    pub name: String,
    pub public: bool,
    pub args: Vec<(String, Ty, u8)>,
    pub ret: Ty,
    pub body: Vec<Stmt>,
}
#[derive(Clone, Debug)]
pub enum Stmt {
    Let(String, Ty, Expr),
    Assign(String, Expr),
    AssignField(Expr, Expr),
    Expr(Expr),
    Return(Expr),
    If(Expr, Vec<Stmt>, Vec<Stmt>),
    For(String, Expr, Vec<Stmt>),
    Loop(Expr, Vec<Stmt>),
    Break,
    Continue,
    Match(Expr, Vec<(String, Option<String>, Vec<Stmt>)>),
}
#[derive(Clone, Debug)]
pub enum Expr {
    Int(i64),
    Bool(bool),
    Text(Vec<u8>),
    Name(String),
    Borrow(bool, Box<Expr>),
    Field(Box<Expr>, String),
    Record(String, Vec<(String, Expr)>),
    Call(String, Vec<Ty>, Vec<Expr>, usize),
    Case(String, String, Option<Box<Expr>>),
    Unary(String, Box<Expr>),
    Binary(String, Box<Expr>, Box<Expr>),
}
#[derive(Clone)]
struct Tok {
    text: String,
    line: usize,
    kind: u8,
}
fn lex(src: &str) -> Result<Vec<Tok>, String> {
    let b = src.as_bytes();
    let mut i = 0;
    let mut line = 1;
    let mut out = Vec::new();
    while i < b.len() {
        let start = i;
        match b[i] {
            b' ' | b'\t' | b'\r' => i += 1,
            b'\n' => {
                line += 1;
                i += 1;
            }
            b'/' if b.get(i + 1) == Some(&b'/') => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                i += 1;
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                    i += 1;
                }
                out.push(Tok {
                    text: src[start..i].into(),
                    line,
                    kind: 1,
                });
            }
            b'0'..=b'9' => {
                i += 1;
                while i < b.len() && b[i].is_ascii_digit() {
                    i += 1;
                }
                out.push(Tok {
                    text: src[start..i].into(),
                    line,
                    kind: 2,
                });
            }
            b'"' => {
                i += 1;
                let mut bytes = Vec::new();
                let mut closed = false;
                while i < b.len() {
                    if b[i] == b'"' {
                        i += 1;
                        closed = true;
                        break;
                    }
                    if b[i] == b'\n' {
                        return Err(format!("line {line}: newline in string"));
                    }
                    if b[i] == b'\\' {
                        i += 1;
                        let c = *b.get(i).ok_or_else(|| format!("line {line}: unterminated escape"))?;
                        bytes.push(match c {
                            b'n' => b'\n',
                            b'r' => b'\r',
                            b't' => b'\t',
                            b'"' => b'"',
                            b'\\' => b'\\',
                            _ => return Err(format!("line {line}: invalid escape")),
                        });
                        i += 1;
                    } else {
                        bytes.push(b[i]);
                        i += 1;
                    }
                }
                if !closed {
                    return Err(format!("line {line}: unterminated string"));
                }
                out.push(Tok {
                    text: String::from_utf8(bytes).map_err(|_| format!("line {line}: invalid UTF-8 literal"))?,
                    line,
                    kind: 3,
                });
            }
            b'(' | b')' | b'{' | b'}' | b'[' | b']' | b':' | b';' | b',' | b'.' | b'+' | b'-' | b'*' | b'/' | b'%'
            | b'!' | b'=' | b'<' | b'>' | b'&' | b'|' => {
                i += 1;
                if b.get(i).is_some()
                    && matches!(
                        &b[start..i + 1],
                        b"->" | b"=>" | b"==" | b"!=" | b"<=" | b">=" | b"&&" | b"||" | b".."
                    )
                {
                    i += 1;
                } else if b[start] == b'|' {
                    return Err(format!("line {line}: incomplete operator"));
                }
                out.push(Tok {
                    text: src[start..i].into(),
                    line,
                    kind: 0,
                });
            }
            _ => return Err(format!("line {line}: unexpected character")),
        }
    }
    out.push(Tok {
        text: String::new(),
        line,
        kind: 0,
    });
    Ok(out)
}
pub fn is_source(src: &str) -> bool {
    let mut s = src.as_bytes();
    loop {
        s = s.trim_ascii_start();
        if s.starts_with(b"//") {
            if let Some(i) = s.iter().position(|b| *b == b'\n') {
                s = &s[i + 1..];
                continue;
            }
            return false;
        }
        break;
    }
    if !s.starts_with(b"module") || s.get(6).is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_') {
        return false;
    }
    let mut rest = &s[6..];
    rest = rest.trim_ascii_start();
    let end = rest
        .iter()
        .position(|b| !b.is_ascii_alphanumeric() && *b != b'_')
        .unwrap_or(rest.len());
    if end == 0 || !(rest[0].is_ascii_alphabetic() || rest[0] == b'_') {
        return false;
    }
    rest[end..].trim_ascii_start().starts_with(b";")
}
struct Parser {
    tokens: Vec<Tok>,
    pos: usize,
    depth: usize,
}
impl Parser {
    fn nest<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T, String>) -> Result<T, String> {
        if self.depth >= 128 {
            return Err("source nesting exceeds core limit".into());
        }
        self.depth += 1;
        let result = f(self);
        self.depth -= 1;
        result
    }
    fn cur(&self) -> &Tok {
        &self.tokens[self.pos]
    }
    fn at(&self, s: &str) -> bool {
        self.cur().kind != 3 && self.cur().text == s
    }
    fn eat(&mut self, s: &str) -> bool {
        if self.at(s) {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    fn need(&mut self, s: &str) -> Result<(), String> {
        if self.eat(s) {
            Ok(())
        } else {
            Err(format!(
                "line {}: expected `{s}`, found `{}`",
                self.cur().line,
                self.cur().text
            ))
        }
    }
    fn name(&mut self) -> Result<String, String> {
        let t = self.cur();
        if t.kind != 1
            || matches!(
                t.text.as_str(),
                "module"
                    | "import"
                    | "fn"
                    | "pub"
                    | "let"
                    | "return"
                    | "for"
                    | "loop"
                    | "break"
                    | "continue"
                    | "in"
                    | "if"
                    | "else"
                    | "match"
                    | "mut"
                    | "true"
                    | "false"
            )
        {
            return Err(format!("line {}: expected identifier", t.line));
        }
        let n = t.text.clone();
        self.pos += 1;
        Ok(n)
    }
    fn ty(&mut self) -> Result<Ty, String> {
        self.nest(|p| p.ty_inner())
    }
    fn ty_inner(&mut self) -> Result<Ty, String> {
        let mut s = self.name()?;
        if self.eat(".") {
            s.push('.');
            s.push_str(&self.name()?);
        }
        Ok(match s.as_str() {
            "Int" => Ty::Int,
            "Bool" => Ty::Bool,
            "Bytes" => Ty::Bytes,
            "Process" => Ty::Process,
            "Seq" => {
                self.need("[")?;
                let t = self.ty()?;
                self.need("]")?;
                Ty::Seq(Box::new(t))
            }
            "Option" => {
                self.need("[")?;
                let t = self.ty()?;
                self.need("]")?;
                Ty::Option(Box::new(t))
            }
            "Result" => {
                self.need("[")?;
                let a = self.ty()?;
                self.need(",")?;
                let b = self.ty()?;
                self.need("]")?;
                Ty::Result(Box::new(a), Box::new(b))
            }
            _ => Ty::Named(s),
        })
    }
    fn fields(&mut self) -> Result<Vec<(String, Ty)>, String> {
        self.need("{")?;
        let mut fields = Vec::new();
        let mut seen = HashSet::new();
        while !self.eat("}") {
            let name = self.name()?;
            if !seen.insert(name.clone()) {
                return Err(format!("duplicate field {name}"));
            }
            self.need(":")?;
            let ty = self.ty()?;
            self.need(";")?;
            fields.push((name, ty));
        }
        Ok(fields)
    }
    fn expr_list(&mut self) -> Result<Vec<Expr>, String> {
        self.need("(")?;
        let mut args = Vec::new();
        if !self.eat(")") {
            loop {
                args.push(self.expr(0)?);
                if self.eat(")") {
                    break;
                }
                self.need(",")?;
            }
        }
        Ok(args)
    }
    fn expr(&mut self, min: u8) -> Result<Expr, String> {
        self.nest(|p| p.expr_inner(min))
    }
    fn expr_inner(&mut self, min: u8) -> Result<Expr, String> {
        let mut e = if self.eat("&") {
            Expr::Borrow(self.eat("mut"), Box::new(self.expr(7)?))
        } else if self.eat("-") {
            if self.cur().kind == 2 && self.cur().text == "9223372036854775808" {
                self.pos += 1;
                Expr::Int(i64::MIN)
            } else {
                Expr::Unary("-".into(), Box::new(self.expr(7)?))
            }
        } else if self.eat("!") {
            Expr::Unary("!".into(), Box::new(self.expr(7)?))
        } else if self.eat("(") {
            let e = self.expr(0)?;
            self.need(")")?;
            e
        } else {
            let t = self.cur().clone();
            self.pos += 1;
            match t.kind {
                2 => Expr::Int(
                    t.text
                        .parse()
                        .map_err(|_| format!("line {}: integer overflow", t.line))?,
                ),
                3 => Expr::Text(t.text.into_bytes()),
                1 if t.text == "true" => Expr::Bool(true),
                1 if t.text == "false" => Expr::Bool(false),
                1 => {
                    let mut name = t.text;
                    while self.at(".")
                        && self.tokens.get(self.pos + 1).is_some_and(|t| t.kind == 1)
                        && (name.chars().next().is_some_and(char::is_uppercase)
                            || self
                                .tokens
                                .get(self.pos + 2)
                                .is_some_and(|t| t.text == "(" || t.text == "{"))
                    {
                        self.pos += 1;
                        name.push('.');
                        name.push_str(&self.name()?);
                    }
                    if self.at("{")
                        && name
                            .rsplit('.')
                            .next()
                            .is_some_and(|n| n.chars().next().is_some_and(char::is_uppercase))
                    {
                        self.need("{")?;
                        let mut fields = Vec::new();
                        if !self.eat("}") {
                            loop {
                                let key = self.name()?;
                                self.need(":")?;
                                fields.push((key, self.expr(0)?));
                                if self.eat("}") {
                                    break;
                                }
                                self.need(",")?;
                            }
                        }
                        Expr::Record(name, fields)
                    } else {
                        let mut generics = Vec::new();
                        if self.eat("[") {
                            loop {
                                generics.push(self.ty()?);
                                if self.eat("]") {
                                    break;
                                }
                                self.need(",")?;
                            }
                        }
                        if self.at("(") {
                            Expr::Call(name, generics, self.expr_list()?, t.line)
                        } else {
                            if !generics.is_empty() {
                                return Err("type arguments require a call".into());
                            }
                            if let Some((base, member)) = name.rsplit_once('.') {
                                Expr::Case(base.into(), member.into(), None)
                            } else {
                                Expr::Name(name)
                            }
                        }
                    }
                }
                _ => return Err(format!("line {}: expected expression", t.line)),
            }
        };
        loop {
            if self.at(".") {
                self.pos += 1;
                let field = self.name()?;
                e = Expr::Field(Box::new(e), field);
                continue;
            }
            let op = self.cur().text.as_str();
            let prec = if self.cur().kind == 0 {
                match op {
                    "||" => 1,
                    "&&" => 2,
                    "==" | "!=" => 3,
                    "<" | "<=" | ">" | ">=" => 4,
                    "+" | "-" => 5,
                    "*" | "/" | "%" => 6,
                    _ => 0,
                }
            } else {
                0
            };
            if prec == 0 || prec < min {
                break;
            }
            let op = op.to_owned();
            self.pos += 1;
            let rhs = self.expr(prec + 1)?;
            e = Expr::Binary(op, Box::new(e), Box::new(rhs));
        }
        Ok(e)
    }
    fn conditional(&mut self) -> Result<Stmt, String> {
        self.nest(|p| {
            let condition = p.expr(0)?;
            let yes = p.block()?;
            let no = if p.eat("else") {
                if p.eat("if") {
                    vec![p.conditional()?]
                } else {
                    p.block()?
                }
            } else {
                Vec::new()
            };
            Ok(Stmt::If(condition, yes, no))
        })
    }
    fn block(&mut self) -> Result<Vec<Stmt>, String> {
        self.nest(|p| p.block_inner())
    }
    fn block_inner(&mut self) -> Result<Vec<Stmt>, String> {
        self.need("{")?;
        let mut out = Vec::new();
        while !self.eat("}") {
            if self.at("") {
                return Err("unterminated block".into());
            }
            if self.eat("let") {
                let n = self.name()?;
                self.need(":")?;
                let ty = self.ty()?;
                self.need("=")?;
                let e = self.expr(0)?;
                self.need(";")?;
                out.push(Stmt::Let(n, ty, e));
            } else if self.eat("return") {
                let e = self.expr(0)?;
                self.need(";")?;
                out.push(Stmt::Return(e));
            } else if self.eat("if") {
                out.push(self.conditional()?);
            } else if self.eat("for") {
                let n = self.name()?;
                self.need("in")?;
                self.need("0")?;
                self.need("..")?;
                let lim = self.expr(0)?;
                let body = self.block()?;
                out.push(Stmt::For(n, lim, body));
            } else if self.eat("loop") {
                let limit = self.expr(0)?;
                let body = self.block()?;
                out.push(Stmt::Loop(limit, body));
            } else if self.eat("break") {
                self.need(";")?;
                out.push(Stmt::Break);
            } else if self.eat("continue") {
                self.need(";")?;
                out.push(Stmt::Continue);
            } else if self.eat("match") {
                let e = self.expr(0)?;
                self.need("{")?;
                let mut arms = Vec::new();
                while !self.eat("}") {
                    let mut case = self.name()?;
                    self.need(".")?;
                    case.push('.');
                    case.push_str(&self.name()?);
                    if self.eat(".") {
                        case.push('.');
                        case.push_str(&self.name()?);
                    }
                    let bind = if self.eat("(") {
                        let n = self.name()?;
                        self.need(")")?;
                        Some(n)
                    } else {
                        None
                    };
                    self.need("=>")?;
                    let body = self.block()?;
                    self.eat(",");
                    arms.push((case, bind, body));
                }
                out.push(Stmt::Match(e, arms));
            } else if self.cur().kind == 1 && self.tokens.get(self.pos + 1).is_some_and(|t| t.text == "=") {
                let n = self.name()?;
                self.need("=")?;
                let e = self.expr(0)?;
                self.need(";")?;
                out.push(Stmt::Assign(n, e));
            } else {
                let target = self.expr(0)?;
                if self.eat("=") {
                    let e = self.expr(0)?;
                    self.need(";")?;
                    if !matches!(target, Expr::Field(..)) {
                        return Err("field assignment requires a named record field".into());
                    }
                    out.push(Stmt::AssignField(target, e));
                } else {
                    self.need(";")?;
                    out.push(Stmt::Expr(target));
                }
            }
        }
        Ok(out)
    }
}
pub fn parse(src: &str) -> Result<Module, String> {
    let mut p = Parser {
        tokens: lex(src)?,
        pos: 0,
        depth: 0,
    };
    p.need("module")?;
    let name = p.name()?;
    p.need(";")?;
    let mut m = Module {
        name,
        imports: Vec::new(),
        public_types: HashSet::new(),
        records: Vec::new(),
        variants: Vec::new(),
        functions: Vec::new(),
    };
    while !p.at("") {
        if p.eat("import") {
            if p.cur().kind != 3 {
                return Err("import requires quoted relative path".into());
            }
            m.imports.push(p.cur().text.clone());
            p.pos += 1;
            p.need(";")?;
        } else {
            let public = p.eat("pub");
            if p.eat("record") {
                let n = p.name()?;
                if public {
                    m.public_types.insert(n.clone());
                }
                m.records.push((n, p.fields()?));
            } else if p.eat("variant") {
                let n = p.name()?;
                if public {
                    m.public_types.insert(n.clone());
                }
                p.need("{")?;
                let mut cases = Vec::new();
                while !p.eat("}") {
                    let c = p.name()?;
                    let t = if p.eat("(") {
                        let t = p.ty()?;
                        p.need(")")?;
                        Some(t)
                    } else {
                        None
                    };
                    cases.push((c, t));
                    if !p.eat("}") {
                        p.need(",")?;
                    } else {
                        break;
                    }
                }
                m.variants.push((n, cases));
            } else {
                p.need("fn")?;
                let name = p.name()?;
                p.need("(")?;
                let mut args = Vec::new();
                if !p.eat(")") {
                    loop {
                        let n = p.name()?;
                        p.need(":")?;
                        let mode = if p.eat("&") {
                            if p.eat("mut") {
                                2
                            } else {
                                1
                            }
                        } else {
                            0
                        };
                        args.push((n, p.ty()?, mode));
                        if p.eat(")") {
                            break;
                        }
                        p.need(",")?;
                    }
                }
                p.need("->")?;
                let ret = p.ty()?;
                let body = p.block()?;
                m.functions.push(Function {
                    name,
                    public,
                    args,
                    ret,
                    body,
                });
            }
        }
    }
    Ok(m)
}

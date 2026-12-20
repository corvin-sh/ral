    pub struct Buffer<T> { data:Vec<T>, limit:usize }
    impl<T> std::ops::Deref for Buffer<T> {type Target=[T];fn deref(&self)->&[T]{&self.data}}
    impl<T> std::ops::DerefMut for Buffer<T> {fn deref_mut(&mut self)->&mut [T]{&mut self.data}}
    pub struct Process { pub f_status:i64, pub f_stdout:Buffer<u8>, pub f_stderr:Buffer<u8> }
    pub fn sha256(input:&[u8])->R<Buffer<u8>> { let digest=ring::digest::digest(&ring::digest::SHA256,input);literal(digest.as_ref()) }
    pub fn literal(data:&[u8])->R<Buffer<u8>> { let mut out=bytes(i64::try_from(data.len()).map_err(|_|"resource: literal too large".to_owned())?)?; grow(&mut out.data,data.len())?;out.data.extend_from_slice(data); Ok(out) }
    pub fn append_to<T>(v:&mut Buffer<T>,item:T)->R<i64> { tick()?; if v.data.len()==v.limit{return Err("resource: sequence capacity exhausted".into())}grow(&mut v.data,1)?;v.data.push(item);length(v) }
    pub fn set_at<T>(v:&mut Buffer<T>,i:i64,item:T)->R<i64> { tick()?; let i=idx(i,v.data.len())?;v.data[i]=item;length(v) }
    pub fn push_to(v:&mut Buffer<u8>,item:i64)->R<i64> { tick()?;let b:u8=item.try_into().map_err(|_|"bounds: byte outside 0..255".to_owned())?;if v.data.len()==v.limit{return Err("resource: byte builder capacity exhausted".into())}grow(&mut v.data,1)?;v.data.push(b);length(v) }
    pub fn append_bytes_to(out:&mut Buffer<u8>,input:&[u8],start:i64,count:i64)->R<i64> {
        tick()?;
        let start:usize=start.try_into().map_err(|_|"bounds: negative byte range start".to_owned())?;
        let count:usize=count.try_into().map_err(|_|"bounds: negative byte range length".to_owned())?;
        let end=start.checked_add(count).ok_or("bounds: byte range overflow")?;
        let source=input.get(start..end).ok_or("bounds: invalid byte range")?;
        if count>out.limit-out.data.len(){return Err("resource: byte builder capacity exhausted".into())}
        grow(&mut out.data,count)?;
        out.data.extend_from_slice(source);
        length(out)
    }
    pub fn pop<T>(v:&mut Buffer<T>)->R<T> {tick()?;v.data.pop().ok_or_else(||"bounds: pop from empty sequence".into())}
    pub fn truncate<T>(v:&mut Buffer<T>,n:i64)->R<i64> {tick()?;let n:usize=n.try_into().map_err(|_|"bounds: negative truncate length".to_owned())?;if n>v.data.len(){return Err("bounds: truncate beyond sequence length".into())}v.data.truncate(n);length(v)}
    use std::io::{Read, Write};
    use std::path::{Component, Path, PathBuf};
    use std::sync::atomic::{AtomicU64, Ordering};
    static STEPS: AtomicU64 = AtomicU64::new(0);
    static RUN_ID:AtomicU64=AtomicU64::new(0);
    const MAX_STEPS: u64 = 20_000_000;
    const MAX_BUFFER: usize = 64 * 1024 * 1024;
    pub type R<T> = Result<T, String>;
    pub fn tick() -> R<()> { if STEPS.fetch_add(1, Ordering::Relaxed) >= MAX_STEPS { Err("resource: step budget exhausted".into()) } else { Ok(()) } }
    pub fn count(n: i64) -> R<std::ops::Range<usize>> { let n = bound(n)?; Ok(0..n) }
    fn bound(n: i64) -> R<usize> { let u: usize = n.try_into().map_err(|_| "resource: negative capacity".to_owned())?; if u > MAX_BUFFER { return Err("resource: capacity exceeds maximum".into()); } Ok(u) }
    fn grow<T>(data:&mut Vec<T>,n:usize)->R<()> { data.try_reserve(n).map_err(|_|"resource: allocation failed".to_owned()) }
    pub fn length<T>(v: &[T]) -> R<i64> { i64::try_from(v.len()).map_err(|_| "resource: length overflow".into()) }
    pub fn idx(i: i64, len: usize) -> R<usize> { let u: usize = i.try_into().map_err(|_| "bounds: negative index".to_owned())?; if u >= len { Err("bounds: index out of range".into()) } else { Ok(u) } }
    pub fn get(v: &[u8], i: i64) -> R<i64> { Ok(i64::from(v[idx(i,v.len())?])) }
    pub fn at<T>(v: &[T], i: i64) -> R<&T> { Ok(&v[idx(i,v.len())?]) }
    pub fn bytes(cap: i64) -> R<Buffer<u8>> { let cap=bound(cap)?;Ok(Buffer{data:Vec::new(),limit:cap}) }
    pub fn seq<T>(cap: i64) -> R<Buffer<T>> { let cap=bound(cap)?; if std::mem::size_of::<T>() > 0 && cap > MAX_BUFFER / std::mem::size_of::<T>() {return Err("resource: sequence exceeds byte capacity".into())}Ok(Buffer{data:Vec::new(),limit:cap}) }
    // Owned and borrowed buffers share one implementation of checks, ticks and commits.
    pub fn push(mut v: Buffer<u8>, byte: i64) -> R<Buffer<u8>> { push_to(&mut v,byte)?; Ok(v) }
    pub fn append<T>(mut v: Buffer<T>, item: T) -> R<Buffer<T>> { append_to(&mut v,item)?; Ok(v) }
    pub fn replace<T>(mut v: Buffer<T>, i: i64, item: T) -> R<Buffer<T>> { set_at(&mut v,i,item)?; Ok(v) }
    pub fn slice(v: &[u8], start: i64, len: i64, cap: i64) -> R<Buffer<u8>> {
        let a:usize=start.try_into().map_err(|_|"bounds: negative slice start".to_owned())?;
        let n=bound(len)?;let cap=bound(cap)?;
        if n>cap||a.checked_add(n).is_none_or(|end|end>v.len()){return Err("bounds: invalid slice".into())}
        let mut out=bytes(cap as i64)?;grow(&mut out.data,n)?;out.data.extend_from_slice(&v[a..a+n]);Ok(out)
    }
    pub fn equal(a: &[u8], b: &[u8]) -> bool { a == b }
    pub fn compare(a: &[u8], b: &[u8]) -> i64 { match a.cmp(b) { std::cmp::Ordering::Less => -1, std::cmp::Ordering::Equal => 0, std::cmp::Ordering::Greater => 1 } }
    pub fn add(a:i64,b:i64)->R<i64>{a.checked_add(b).ok_or_else(||"arithmetic: addition overflow".into())}
    pub fn sub(a:i64,b:i64)->R<i64>{a.checked_sub(b).ok_or_else(||"arithmetic: subtraction overflow".into())}
    pub fn mul(a:i64,b:i64)->R<i64>{a.checked_mul(b).ok_or_else(||"arithmetic: multiplication overflow".into())}
    pub fn div(a:i64,b:i64)->R<i64>{a.checked_div(b).ok_or_else(||"arithmetic: division by zero or overflow".into())}
    pub fn rem(a:i64,b:i64)->R<i64>{a.checked_rem(b).ok_or_else(||"arithmetic: remainder by zero or overflow".into())}
    pub fn neg(a:i64)->R<i64>{a.checked_neg().ok_or_else(||"arithmetic: negation overflow".into())}
    pub fn stdin(cap:i64)->R<Buffer<u8>> { read_to(std::io::stdin(),cap) }
    pub fn arg(i:i64,cap:i64)->R<Buffer<u8>> { let idx:usize=i.try_into().map_err(|_|"bounds: negative argument index".to_owned())?;let a=std::env::args_os().nth(idx).ok_or_else(||"bounds: missing argument".to_owned())?;let value=a.to_str().ok_or_else(||"host: non-UTF8 argument".to_owned())?.as_bytes();let c=bound(cap)?;if value.len()>c{return Err("resource: argument too long".into())}let mut v=bytes(cap)?;grow(&mut v.data,value.len())?;v.data.extend_from_slice(value);Ok(v) }
    pub fn arg_count()->R<i64> { let count=std::env::args_os().take(4097).count();if count>4096{return Err("resource: too many arguments".into())}Ok(count as i64) }
    fn read_to(mut input:impl Read,cap:i64)->R<Buffer<u8>> { let cap=bound(cap)?;let mut out=bytes(cap as i64)?;let mut chunk=[0_u8;8192];loop{tick()?;let n=input.read(&mut chunk).map_err(|e|format!("host: read: {e}"))?;if n==0{break}if n>cap-out.data.len(){return Err("resource: input too large".into())}grow(&mut out.data,n)?;out.data.extend_from_slice(&chunk[..n]);}Ok(out) }
    pub fn stdout(data:&[u8])->R<i64> { let mut w=std::io::stdout().lock(); w.write_all(data).and_then(|()|w.flush()).map_err(|e|format!("host: stdout: {e}"))?; length(data) }
    pub fn stderr(data:&[u8])->R<i64> {let mut w=std::io::stderr().lock();w.write_all(data).and_then(|()|w.flush()).map_err(|e|format!("host: stderr: {e}"))?;length(data)}
    pub fn stamp()->R<Buffer<u8>> {
        let now=std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_err(|_|"host: clock before Unix epoch".to_owned())?.as_nanos();
        let count=u128::from(RUN_ID.fetch_add(1,Ordering::Relaxed));
        let stamp=now.checked_add(count).ok_or("resource: run timestamp overflow")?;
        literal(format!("{}-{stamp}",std::process::id()).as_bytes())
    }
    fn root(key:&str)->R<PathBuf> { Ok(PathBuf::from(std::env::var_os(key).ok_or_else(||format!("host: missing granted root {key}"))?)) }
    fn root_bytes(key:&str)->R<Buffer<u8>> { let p=root(key)?.canonicalize().map_err(|e|format!("host: granted root: {e}"))?; let text=p.to_str().ok_or_else(||"host: granted root is not UTF-8".to_owned())?; literal(text.as_bytes()) }
    pub fn source_root()->R<Buffer<u8>> { root_bytes("RAL_CORE_SOURCE_ROOT") }
    pub fn output_root()->R<Buffer<u8>> { root_bytes("RAL_CORE_OUTPUT_ROOT") }
    pub fn source_path(relative:&[u8])->R<Buffer<u8>> {
        if relative.len()>4096{return Err("resource: source path exceeds 4096 bytes".into())}
        let text=std::str::from_utf8(relative).map_err(|_|"host: invalid UTF-8 source path".to_owned())?;
        let p=Path::new(text);
        if p.as_os_str().is_empty()||p.is_absolute()||p.components().any(|c|!matches!(c,Component::Normal(_))){return Err("host: source path must be relative without traversal".into())}
        let root=root("RAL_CORE_SOURCE_ROOT")?.canonicalize().map_err(|e|format!("host: granted source root: {e}"))?;
        let mut candidate=root.clone();
        for part in p.components() {candidate.push(part.as_os_str());let meta=std::fs::symlink_metadata(&candidate).map_err(|e|format!("host: source path: {e}"))?;if meta.file_type().is_symlink(){return Err("host: source symlink forbidden".into())}}
        let canonical=candidate.canonicalize().map_err(|e|format!("host: source path: {e}"))?;
        if !canonical.starts_with(&root){return Err("host: source path outside granted root".into())}
        let name=canonical.to_str().ok_or_else(||"host: source path is not UTF-8".to_owned())?;
        literal(name.as_bytes())
    }
    fn path(data:&[u8],root_key:&str)->R<PathBuf> {
        if data.len()>4096{return Err("resource: path exceeds 4096 bytes".into())}
        let text=std::str::from_utf8(data).map_err(|_|"host: invalid UTF-8 path".to_owned())?;
        let p=Path::new(text); if p.as_os_str().is_empty() || p.is_absolute() || p.components().any(|c| !matches!(c,Component::Normal(_))) { return Err("host: path must be relative without traversal".into()); }
        let root=root(root_key)?.canonicalize().map_err(|e|format!("host: granted root: {e}"))?;
        let mut candidate=root.clone(); for c in p.components() { candidate.push(c.as_os_str()); if candidate.exists() { let canon=candidate.canonicalize().map_err(|e|format!("host: path: {e}"))?; if !canon.starts_with(&root) { return Err("host: symlink escape".into()); } candidate=canon; } }
        Ok(candidate)
    }
    pub fn file_read(p:&[u8],cap:i64)->R<Buffer<u8>> { read_to(std::fs::File::open(path(p,"RAL_CORE_SOURCE_ROOT")?).map_err(|e|format!("host: open: {e}"))?,cap) }
    pub fn output_read(p:&[u8],cap:i64)->R<Buffer<u8>> { read_to(std::fs::File::open(path(p,"RAL_CORE_OUTPUT_ROOT")?).map_err(|e|format!("host: open output: {e}"))?,cap) }
    pub fn file_create(p:&[u8],data:&[u8])->R<i64> { let p=path(p,"RAL_CORE_OUTPUT_ROOT")?; let mut f=std::fs::OpenOptions::new().write(true).create_new(true).open(&p).map_err(|e|format!("host: create: {e}"))?; f.write_all(data).and_then(|()|f.flush()).map_err(|e|format!("host: write: {e}"))?; length(data) }
    pub fn dir_create(p:&[u8])->R<i64> { std::fs::create_dir(path(p,"RAL_CORE_OUTPUT_ROOT")?).map_err(|e|format!("host: mkdir: {e}"))?; Ok(0) }
    pub fn dir_parents(p:&[u8])->R<i64> {std::fs::create_dir_all(path(p,"RAL_CORE_OUTPUT_ROOT")?).map_err(|e|format!("host: mkdir parents: {e}"))?;Ok(0)}
    pub fn run_dir(prefix:&[u8])->R<Buffer<u8>> {
        let prefix=std::str::from_utf8(prefix).map_err(|_|"host: run prefix not UTF-8".to_owned())?;
        if prefix.is_empty()||prefix.len()>48||!prefix.bytes().all(|b|b.is_ascii_alphanumeric()||b==b'-'||b==b'_'){return Err("host: invalid run prefix".into())}
        let now=std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_err(|_|"host: clock before Unix epoch".to_owned())?.as_nanos();
        for _ in 0..128 {let n=RUN_ID.fetch_add(1,Ordering::Relaxed);let name=format!("{prefix}-{}-{now:x}-{n:x}",std::process::id());let p=path(name.as_bytes(),"RAL_CORE_OUTPUT_ROOT")?;match std::fs::create_dir(&p){Ok(())=>return literal(name.as_bytes()),Err(e) if e.kind()==std::io::ErrorKind::AlreadyExists=>continue,Err(e)=>return Err(format!("host: create run directory: {e}"))}}
        Err("resource: no unique run directory after 128 attempts".into())
    }
    pub fn self_path()->R<Buffer<u8>> {
        let path=std::env::current_exe().and_then(|p|p.canonicalize()).map_err(|e|format!("host: current executable path: {e}"))?;
        let s=path.to_str().ok_or("host: non-UTF8 executable path")?;
        literal(s.as_bytes())
    }
    pub fn self_sha256()->R<Buffer<u8>> {
        let path=std::env::current_exe().map_err(|e|format!("host: current executable: {e}"))?;
        let mut input=std::fs::File::open(path).map_err(|e|format!("host: self open: {e}"))?;
        let mut hash=ring::digest::Context::new(&ring::digest::SHA256);let mut chunk=[0u8;8192];let mut total=0usize;
        loop{tick()?;let n=input.read(&mut chunk).map_err(|e|format!("host: self read: {e}"))?;if n==0{break}total=total.checked_add(n).ok_or("resource: executable size overflow")?;if total>256*1024*1024{return Err("resource: executable exceeds hash limit".into())}hash.update(&chunk[..n]);}
        literal(hash.finish().as_ref())
    }
    pub fn install_executable(from:&[u8],to:&[u8])->R<i64> {
        tool_granted("cargo")?;
        let source=path(from,"RAL_CORE_OUTPUT_ROOT")?;let target=path(to,"RAL_CORE_OUTPUT_ROOT")?;
        let mut input=std::fs::File::open(&source).map_err(|e|format!("host: executable open: {e}"))?;
        let meta=input.metadata().map_err(|e|format!("host: executable metadata: {e}"))?;
        if !meta.is_file()||meta.len()>256*1024*1024{return Err("resource: executable not regular or exceeds 256 MiB".into())}
        if target.exists(){return Err("host: executable target already exists".into())}
        let parent=target.parent().ok_or("host: executable has no parent")?;
        let mut staged=None;for _ in 0..128 {let n=RUN_ID.fetch_add(1,Ordering::Relaxed);let name=format!(".ral-install-{}-{n:x}",std::process::id());let p=parent.join(name);match std::fs::OpenOptions::new().write(true).create_new(true).open(&p){Ok(f)=>{staged=Some((p,f));break},Err(e) if e.kind()==std::io::ErrorKind::AlreadyExists=>continue,Err(e)=>return Err(format!("host: stage executable: {e}"))}}
        let (stage,mut output)=staged.ok_or("resource: no unique executable staging file")?;
        let result=(||->R<()> {
            let copied=std::io::copy(&mut (&mut input).take(256*1024*1024+1),&mut output).map_err(|e|format!("host: copy executable: {e}"))?;
            if copied!=meta.len(){return Err("resource: executable changed or exceeded size limit during copy".into())}
            #[cfg(unix)] {use std::os::unix::fs::PermissionsExt;std::fs::set_permissions(&stage,std::fs::Permissions::from_mode(0o700)).map_err(|e|format!("host: executable permissions: {e}"))?;}
            #[cfg(not(unix))] {return Err("host: executable install requires Unix file modes".into())}
            output.sync_all().map_err(|e|format!("host: sync executable: {e}"))?;
            std::fs::hard_link(&stage,&target).map_err(|e|format!("host: publish executable: {e}"))?;
            Ok(())
        })();
        let _=std::fs::remove_file(&stage);result?;Ok(0)
    }
    fn tool_granted(tool:&str)->R<()> {
        let raw=std::env::var_os("RAL_CORE_TOOLS").ok_or("host: no process tools granted")?;
        let text=raw.to_str().ok_or("host: non-UTF8 tool grants")?;
        if text.is_empty()||text.split(',').any(|id|!matches!(id,"cargo"|"z3"|"proof-check"|"proof-certify"|"proof-outcomes"|"proof-owned")){return Err("host: invalid process tool grants".into())}
        if text.split(',').any(|id|id==tool){Ok(())}else{Err(format!("host: tool {tool} not granted"))}
    }
    fn granted_file(argument:&str,source:&Path,output:&Path,only_output:bool)->R<()> {
        let p=Path::new(argument);let p=if p.is_absolute(){p.to_owned()}else{output.join(p)};
        let canonical=p.canonicalize().map_err(|e|format!("host: tool input path: {e}"))?;
        if canonical.starts_with(output)||(!only_output&&canonical.starts_with(source)){Ok(())}else{Err("host: tool path outside granted roots".into())}
    }
    fn tool_args(tool:&str,args:&[Buffer<u8>],source:&Path,output:&Path)->R<()> {
        let arguments=args.iter().map(|a|std::str::from_utf8(a).map_err(|_|"host: non-UTF8 tool argument".to_owned())).collect::<R<Vec<_>>>()?;
        match tool {
            "cargo"=>{
                if arguments.len()==1&&arguments[0]=="--version"{return Ok(())}
                if !arguments.first().is_some_and(|a|matches!(*a,"build"|"check")){return Err("host: cargo command denied".into())}
                let mut i=1;let mut manifest=false;
                while i<arguments.len(){match arguments[i]{
                    "--release"|"--locked"|"--offline"|"--quiet"=>{i+=1;},
                    "--manifest-path"=>{let next=arguments.get(i+1).ok_or("host: missing cargo manifest path")?;granted_file(next,source,output,true)?;if !next.ends_with("Cargo.toml"){return Err("host: cargo manifest must be Cargo.toml".into())}manifest=true;i+=2;},
                    "--target-dir"=>{let next=arguments.get(i+1).ok_or("host: missing cargo target dir")?;let p=Path::new(next);if p.is_absolute()||p.components().any(|c|!matches!(c,Component::Normal(_))){return Err("host: cargo target dir must be relative".into())}let absolute=output.join(p);let parent=absolute.parent().ok_or("host: cargo target dir without parent")?;granted_file(parent.to_str().ok_or("host: non-UTF8 target path")?,source,output,true)?;i+=2;},
                    _=>return Err("host: cargo option denied".into())
                }}
                if manifest{Ok(())}else{Err("host: cargo manifest path required".into())}
            },
            "z3"=>{
                if arguments.len()==1&&arguments[0]=="-version"{return Ok(())}
                if arguments.len()!=2||arguments[0]!="-smt2"{return Err("host: z3 expects -smt2 and one granted SMT path".into())}
                granted_file(arguments[1],source,output,false)
            },
            "proof-check"|"proof-certify"|"proof-outcomes"|"proof-owned"=>{
                let flag=if tool=="proof-certify"{"--build-dir"}else{"--output"};
                if arguments.len()!=2||arguments[0]!=flag{return Err("host: proof runner requires its fixed output-directory option".into())}
                let supplied=Path::new(arguments[1]);
                let relative=if supplied.is_absolute(){supplied.strip_prefix(output).map_err(|_|"host: proof output outside granted root".to_owned())?}else{supplied};
                let text=relative.to_str().ok_or("host: proof output is not UTF-8")?;
                path(text.as_bytes(),"RAL_CORE_OUTPUT_ROOT")?;
                if tool=="proof-certify"{granted_file(arguments[1],source,output,true)?;}
                Ok(())
            },
            _=>Err("host: tool not in closed allowlist".into())
        }
    }
    fn terminate(child:&mut std::process::Child)->String {
        let mut note=String::new();
        #[cfg(unix)] {
            if let Ok(id)=i32::try_from(child.id()){
                let result=unsafe{libc::kill(-id,libc::SIGKILL)};
                if result!=0 {let e=std::io::Error::last_os_error();if e.raw_os_error()!=Some(libc::ESRCH){note.push_str(&format!("; process-group kill: {e}"));}}
            }else{note.push_str("; process-group ID out of range");}
        }
        let _=child.kill();
        if let Err(e)=child.wait(){note.push_str(&format!("; child reap: {e}"))}
        note
    }
    pub fn process(tool:&[u8],args:&[Buffer<u8>],timeout_ms:i64,cap:i64)->R<Process> {
        use std::process::{Command,Stdio};use std::time::{Duration,Instant};
        let cap=bound(cap)?;let timeout: u64=timeout_ms.try_into().map_err(|_|"resource: negative process deadline".to_owned())?;
        if timeout==0||timeout>600_000{return Err("resource: process deadline exceeds maximum".into())}
        let source=root("RAL_CORE_SOURCE_ROOT")?.canonicalize().map_err(|e|format!("host: source root: {e}"))?;
        let output=root("RAL_CORE_OUTPUT_ROOT")?.canonicalize().map_err(|e|format!("host: output root: {e}"))?;
        let tool=std::str::from_utf8(tool).map_err(|_|"host: invalid tool ID".to_owned())?;
        tool_granted(tool)?;
        if args.len()>4096||args.iter().try_fold(0usize,|total,a|total.checked_add(a.len())).is_none_or(|bytes|bytes>1_048_576){return Err("resource: tool arguments exceed bound".into())}
        tool_args(tool,args,&source,&output)?;
        let mut cmd=match tool {
            "z3"=>Command::new("z3"),"cargo"=>Command::new("cargo"),
            "proof-check"|"proof-certify"|"proof-outcomes"|"proof-owned"=>{
                let (script,expected)=match tool{
                    "proof-check"=>("proofs/check.py","cdae9fe93e11c3314702414c2a209e818086facaa3b6e2a128ed97ee92cc3ef7"),
                    "proof-certify"=>("proofs/certify.py","e76ed01be3e7ccfbc070dd54a42519891da3e0b0dc67471c6c55c8d246887445"),
                    "proof-outcomes"=>("proofs/check_outcomes.py","0c5b3e776ed7125bcb4ec067d7e5c85220f22b9c0b8e966d69678dd8bdd31d4a"),
                    _=>("proofs/check_owned.py","e74e563c67b0a5cf03c60381e0a9a890d6a389dd656c05518009f15b9433ad72")
                };
                let pinned=path(script.as_bytes(),"RAL_CORE_SOURCE_ROOT")?;
                let content=read_to(std::fs::File::open(&pinned).map_err(|e|format!("host: proof open: {e}"))?,1_048_576)?;
                let digest=ring::digest::digest(&ring::digest::SHA256,&content);
                let actual=digest.as_ref().iter().map(|b|format!("{b:02x}")).collect::<String>();
                if actual!=expected{return Err("host: pinned proof script hash mismatch".into())}
                let mut command=Command::new("python3");command.arg(pinned);command
            },
            _=>return Err("host: tool not in closed allowlist".into()),
        };
        for arg in args { let text=std::str::from_utf8(arg).map_err(|_|"host: non-UTF8 process argument".to_owned())?;if text.contains('\0'){return Err("host: nul process argument".into())}cmd.arg(text); }
        let spool=run_dir(b"ral-process")?;
        let spool_path=path(&spool,"RAL_CORE_OUTPUT_ROOT")?;
        let out_path=spool_path.join("stdout");let err_path=spool_path.join("stderr");
        let result=(||->R<Process>{
            let out_file=std::fs::OpenOptions::new().write(true).create_new(true).open(&out_path).map_err(|e|format!("host: spool stdout: {e}"))?;
            let err_file=std::fs::OpenOptions::new().write(true).create_new(true).open(&err_path).map_err(|e|format!("host: spool stderr: {e}"))?;
            cmd.current_dir(&output).stdin(Stdio::null()).stdout(Stdio::from(out_file)).stderr(Stdio::from(err_file));
            #[cfg(unix)] {use std::os::unix::process::CommandExt;cmd.process_group(0);}
            // Script provenance, executable path and inherited environment remain trusted boundaries.
            let mut child=cmd.spawn().map_err(|e|format!("host: spawn {tool}: {e}"))?;
            let start=Instant::now();
            let status=loop{
                if let Err(e)=tick(){let note=terminate(&mut child);return Err(format!("{e}{note}"))}
                let status=match child.try_wait(){Ok(status)=>status,Err(e)=>{let note=terminate(&mut child);return Err(format!("host: wait {tool}: {e}{note}"))}};
                if let Some(status)=status{break status}
                let oversized=match [&out_path,&err_path].iter().try_fold(false,|found,path|Ok::<bool,String>(found||std::fs::metadata(path).map_err(|e|format!("host: spool metadata: {e}"))?.len()>cap as u64)){Ok(too_big)=>too_big,Err(e)=>{let note=terminate(&mut child);return Err(format!("{e}{note}"))}};
                if oversized{let note=terminate(&mut child);return Err(format!("resource: process output limit exceeded{note}"))}
                if start.elapsed()>=Duration::from_millis(timeout){let note=terminate(&mut child);return Err(format!("resource: process deadline exceeded{note}"))}
                std::thread::sleep(Duration::from_millis(10));
            };
            let stdout=read_to(std::fs::File::open(&out_path).map_err(|e|format!("host: captured stdout: {e}"))?,cap as i64)?;
            let stderr=read_to(std::fs::File::open(&err_path).map_err(|e|format!("host: captured stderr: {e}"))?,cap as i64)?;
            Ok(Process{f_status:i64::from(status.code().unwrap_or(-1)),f_stdout:stdout,f_stderr:stderr})
        })();
        if result.is_ok(){let _=std::fs::remove_dir_all(&spool_path);}
        result.map_err(|e|format!("{e}; process diagnostics retained at {}",spool_path.display()))
    }
    pub fn fail<T>(message:&[u8])->R<T> { Err(format!("source: {}",String::from_utf8_lossy(message))) }

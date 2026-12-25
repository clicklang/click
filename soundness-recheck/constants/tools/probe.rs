use std::io::{BufRead, Write};
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let threads: usize = std::env::args().nth(1).and_then(|v| v.parse().ok()).unwrap_or(3);
    let input = std::sync::Arc::new(std::sync::Mutex::new(std::io::stdin().lock().lines().map(Result::unwrap).collect::<Vec<_>>().into_iter()));
    let handles: Vec<_> = (0..threads).map(|_| {
        let input = input.clone();
        std::thread::Builder::new().stack_size(64 << 20).spawn(move || loop {
            let Some(line) = input.lock().unwrap().next() else { break };
            let (id, source) = line.split_once('\t').unwrap();
            let (source, c) = source.split_once('\t').map_or((source, None), |(a, b)| (a, Some(b.replace("\\n", "\n"))));
            let source = source.replace("\\n", "\n");
            let result = std::panic::catch_unwind(|| match &c { None => click::surface::verify_click_theorems(&source).map(|_| ()), Some(c) => click::surface::verify_c_sources(&source, &[("a.c", c.as_str())]).map(|_| ()) }.map_err(|e| e.to_string()));
            let text = match result {
                Ok(Ok(())) => "OK".to_string(),
                Ok(Err(e)) => format!("ERR {}", e.replace('\n', " ").chars().take(400).collect::<String>()),
                Err(_) => "PANIC".to_string(),
            };
            let mut out = std::io::stdout().lock();
            writeln!(out, "{id}\t{text}").unwrap();
        }).unwrap()
    }).collect();
    for h in handles { h.join().unwrap(); }
}

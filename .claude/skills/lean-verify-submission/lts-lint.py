import re
import sys

BANNED_WORDS = [
    "sorry", "admit", "axiom", "sorryAx", "native_decide", "unsafe", "partial",
    "implemented_by", "extern", "macro", "macro_rules", "syntax", "notation",
    "elab", "elab_rules", "initialize", "run_cmd", "run_tac", "simproc",
    "attribute", "opaque", "reduceBool", "reduceNat", "dbgTrace", "dbg_trace",
    "IO", "MetaM", "TermElabM", "TacticM", "CommandElabM", "CoreM",
]
BANNED_PATTERNS = [
    (re.compile(r"decide\s*:=\s*true"), "decide := true"),
    (re.compile(r"^\s*#[a-z_]+", re.M), "#-command"),
    (re.compile(r'"'), "double-quote character"),
    (re.compile(r"set_option\s+(trace|debug)\."), "debug option"),
]
WORD = re.compile(r"(?<![A-Za-z0-9_.'])(" + "|".join(map(re.escape, BANNED_WORDS)) + r")(?![A-Za-z0-9_'])")


def lint(path):
    text = open(path, encoding="utf-8").read()
    hits = []
    for n, line in enumerate(text.splitlines(), 1):
        for m in WORD.finditer(line):
            hits.append((n, m.group(1)))
    for rx, name in BANNED_PATTERNS:
        for m in rx.finditer(text):
            hits.append((text.count("\n", 0, m.start()) + 1, name))
    return sorted(set(hits))


def main(paths):
    bad = 0
    for p in paths:
        for n, what in lint(p):
            print(f"{p}:{n}: banned by Left to Solve checker: {what}")
            bad += 1
    print(f"lts-lint: {len(paths)} file(s), {bad} finding(s)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

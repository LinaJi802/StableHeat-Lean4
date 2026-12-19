#!/usr/bin/env python3
"""Recheck the source inventory and the mapping of numbered environments.

This is a consistency check. Proof checking is performed by Lean.
The original manuscript is always read as plain text.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TEX = "manuscript/m12.15_lean.tex"
TEKHASH = "efbda373d7ad7e63ca4789cfc509794d1cfea91beef241ead152c97f5e1697e1"
MATHLIB = "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"
LEAN = "leanprover/lean4:v4.37.0"
BUILD = ROOT / ".lake/build/lib/lean"
BLOCK = re.compile(r"(?m)^-- (\d+\.\d+) ([\w:-]+) \[(\d+)-(\d+)\]$")
TENV = re.compile(r"\\begin\{(theorem|proposition|definition|lemma|remark|corollary)\}"
                  r"(?:\[[^]]*\])?\\label\{([^}]+)\}")


def need(test, msg):
    if not test:
        raise SystemExit("FAILED — " + str(msg))


def digest(name):
    return hashlib.sha256((ROOT / name).read_bytes()).hexdigest()


def numbered():
    """Reconstruct the counters declared in the amsart source."""
    need(digest(TEX) == TEKHASH, "Unexpected manuscript checksum")
    section = index = 0
    current = None
    rows = []
    for n, line in enumerate((ROOT / TEX).read_text(encoding="utf8").splitlines(), 1):
        if line.startswith(r"\section{"):
            section += 1
            index = 0
        if found := TENV.search(line):
            need(current is None, "Unexpected nesting of theorem environments")
            kind, label = found.groups()
            index += 1
            current = (f"{section}.{index}", label, n, kind)
        if current and "\\end{" + current[3] + "}" in line:
            rows.append((*current[:3], n, current[3]))
            current = None
    need(current is None, "Unclosed theorem environment")
    need(Counter(r[-1] for r in rows) == dict(definition=1, theorem=1,
         proposition=9, lemma=14), "Unexpected theorem count")
    return rows


def entries():
    original = numbered()
    text = (ROOT / "checks/Statements.lean").read_text(encoding="utf8")
    headers = list(BLOCK.finditer(text))
    need([(h[1], h[2], int(h[3]), int(h[4])) for h in headers] ==
         [r[:4] for r in original], "Mismatch of TeX and Lean labels or line numbers")
    result = []
    for j, (h, row) in enumerate(zip(headers, original)):
        end = headers[j+1].start() if j+1 < len(headers) else len(text)
        section = text[h.end():end]
        declared = re.findall(r"^#check (StableHeat\.\S+)$", section, re.M)
        audited = re.findall(r"^#print axioms (StableHeat\.\S+)$", section, re.M)
        need(declared and audited and set(audited) <= set(declared), row)
        result.append(dict(number=row[0], label=row[1], start=row[2], end=row[3],
                           kind=row[4], declared=declared, audited=audited,
                           check_line=text.count("\n", 0, h.start())+1))
    return result


def formula_entries(details=False):
    """Check every numbered equation and table against the unmodified manuscript."""
    rows = []
    env = re.compile(r"\\begin\{(equation|align|table)\}(.*?)\\end\{\1\}", re.S)
    tex = (ROOT/TEX).read_text(encoding="utf8")
    counter = Counter()
    for block in env.finditer(tex):
        first = tex.count("\n", 0, block.start()) + 1
        last = tex.count("\n", 0, block.end()) + 1
        section = len(re.findall(r"(?m)^\\section\{",tex[:block.start()]))
        labels = re.findall(r"\\label\{([^}]+)\}", block.group())
        need(labels, f"Unlabelled environment on line {first}")
        for label in labels:
            if block[1] == "table":
                number = "1"
                counter[0] += 1
            else:
                counter[section] += 1
                number = f"{section}.{counter[section]}"
            rows.append((number, label, first, last))
    need(counter == {0:1,1:5,2:42,3:20,4:24}, str(counter))
    text = (ROOT / "checks/FormulaSignatures.lean").read_text(encoding="utf8")
    pattern = re.compile(r"(?m)^-- ([\d.]+) ([\w:-]+) \[(\d+)-(\d+)\]$")
    headers = list(pattern.finditer(text))
    need(len(headers)==len(rows), "Wrong number of formula headers")
    result = []
    for i, h in enumerate(headers):
        stop = headers[i+1].start() if i+1 < len(headers) else len(text)
        need((h[1],h[2],int(h[3]),int(h[4]))==rows[i],(rows[i],h[0]))
        names = re.findall(r"^#check ((?:StableHeat|Manuscript)\.\S+)$",text[h.end():stop],re.M)
        need(names, "Missing declarations for "+h[2])
        result.extend(names)
    need(len(set(r[1] for r in rows))==len(rows), "Duplicate display labels")
    return rows if details else result


CORRECTED = "manuscript/m12.15_lean_corrected.tex"
CORRHASH = "28e6322755fde9c6ea93ff10a3b4b65126a56b7bf9dc854b4fa97cbafc1e4250"


def correction():
    """The entire manuscript edit is the ASCII digit 4 in one inline estimate."""
    src = (ROOT/TEX).read_bytes()
    corrected = (ROOT/CORRECTED).read_bytes()
    sentence = br"$C_\alpha\|\phi\|_\infty^2 T\mu(1)d_i^{2-\alpha}$."
    need(src.count(sentence) == 1 and src.splitlines()[2332] == sentence, "Printed coefficient")
    i = src.index(sentence) + 1
    need(i == 99697 and corrected == src[:i] + b"4" + src[i:], "Unexpected TeX changes")
    need(digest(CORRECTED) == CORRHASH, "Unexpected checksum of corrected source")
    print("TeX correction verified: inserted 4 at byte offset 99697 on line 2333")
    print(f"Corrected TeX SHA256 = {digest(CORRECTED)}")
    original = (ROOT/"checks/PrintedClause.lean").read_text(encoding="utf8")
    varied = (ROOT/"checks/SameDataStatement.lean").read_text(encoding="utf8")
    before = original.split("def AsPrinted : Prop :=", 1)[1].split("\n\n", 1)[0]
    after = varied.split("def ValidFactor (K : ℝ) : Prop :=", 1)[1].split("\n\n", 1)[0]
    need(before.replace("{Ω : Type}", "{Ω : Type u}").replace("≤ printed", "≤ K * printed") == after,
         "The coefficient test changed the hypotheses")
    print("The two coefficient tests have the same hypotheses at universe zero")


def displays():
    """Isolate math displays, skipping comments and the optional spacing after a TeX line break."""
    raw = (ROOT/TEX).read_text(encoding="utf8").split(r"\begin{thebibliography}", 1)[0]
    tex = re.sub(r"(?<!\\)%[^\n]*", "", raw)
    rx = re.compile(r"(?<!\\)\\\[(.*?)\\\]|\\begin\{align\*\}(.*?)\\end\{align\*\}", re.S)
    blocks = list(rx.finditer(tex))
    need(len(blocks) == 249 and sum(m[2] is not None for m in blocks) == 3, "Display count")
    need(sum(s.strip() in (r"\[", r"\begin{align*}") for s in tex.splitlines()) == 249,
         "Unmatched opening delimiters")
    src = (ROOT/"checks/Displays.lean").read_text(encoding="utf8")
    headers = list(re.finditer(r"^-- U(\d+) \[(\d+)-(\d+)\] (定义|假设|直证)$", src, re.M))
    need(len(headers) == len(blocks), "Display headers")
    result = []
    for j, (h, m) in enumerate(zip(headers, blocks)):
        first = tex.count("\n", 0, m.start()) + 1
        last = tex.count("\n", 0, m.end()) + 1
        need((int(h[1]),int(h[2]),int(h[3])) == (j+1,first,last), h[0])
        stop = headers[j+1].start() if j+1 < len(headers) else len(src)
        body = src[h.end():stop]
        names = re.findall(r"^#check ((?:StableHeat|Manuscript)\.\S+)$",body,re.M)
        note = re.search(r"^-- (.+)$",body,re.M)
        need(names and note, "Undocumented display " + h[1])
        result.append(dict(id=j+1, start=first, end=last, mode=h[4], note=note[1],
                           tex=m.group(), declared=names, check_line=src.count("\n",0,h.start())+1))
    need(Counter(r["mode"] for r in result) == {"定义":41, "假设":2, "直证":206},
         "Display classifications")
    return result


def inline_fragments():
    """Return all dollar-delimited fragments before the bibliography, with TeX coordinates."""
    body = (ROOT/TEX).read_text(encoding="utf8")
    text = re.sub(r"(?m)(?<!\\)%[^\n]*", lambda m: " " * len(m[0]), body)
    left, right = text.index(r"\begin{document}"), text.index(r"\begin{thebibliography}")
    matches = list(re.compile(r"(?<!\\)\$(.*?)(?<!\\)\$", re.S).finditer(text, left, right))
    need(len(matches) == 2313 and text[left:right].count("$") == 4626, "Inline math delimiters")
    rows = []
    for i, m in enumerate(matches, 1):
        start = text.count("\n", 0, m.start())+1
        end = text.count("\n", 0, m.end()-1)+1
        need(m[1].strip() and "\n\n" not in m[1], ("Unmatched inline delimiter", start))
        rows.append(dict(id=i, first=start, last=end, tex=body[m.start():m.end()]))
    return rows


def split_passages():
    """Group the document at paragraph, statement, proof and explicit step boundaries.
    TeX displays remain single units when they contain internal blank lines.
    """
    data = inline_fragments()
    lines = [""] + (ROOT/TEX).read_text(encoding="utf8").splitlines()
    first = 1 + next(i for i, l in enumerate(lines) if l.startswith(r"\begin{document}"))
    last = next(i for i, l in enumerate(lines) if l.startswith(r"\begin{thebibliography}"))
    marks, blocked, group, rows = {}, set(), [], []
    for no, label, a, b in formula_entries(details=True):
        marks.setdefault(a, []).append("T1" if label == "tab:shots" else "F"+no)
        blocked.update(range(a+1, b+1))
    for d in displays():
        marks.setdefault(d["start"], []).append("U"+str(d["id"]))
        blocked.update(range(d["start"]+1, d["end"]+1))
    section = ""

    def finish():
        if not group:
            return
        a, b = group[0], group[-1]
        ids = [r["id"] for r in data if a <= r["first"] <= b]
        chunks, tags = [], []
        for j in group:
            if j in marks:
                chunks.append("【"+" ".join(marks[j])+"】")
                tags.extend(marks[j])
            elif j not in blocked:
                part = re.sub(r"(?<!\\)%.*", "", lines[j]).strip()
                if part:
                    chunks.append(part)
        body = " ".join(chunks)
        head = re.sub(r"\\(begin|end|label|subsection|section)\{[^}]+\}|\[.*?\]|【[^】]+】", "", body)
        if not head.strip() and not ids and not tags:
            if any(r"\end{"+k+"}" in body for k in ("proof","lemma","proposition","definition","theorem")):
                rows[-1]["end"] = b
        else:
            rows.append(dict(id=len(rows)+1, start=a, end=b, section=section, fragments=ids, tags=tags, tex=body))
        group.clear()

    for i in range(first, last):
        line = lines[i].strip()
        header = re.search(r"\\(?:sub)?section\{([^}]+)\}", line)
        start = re.search(r"\\(?:begin\{(?:definition|lemma|theorem|proposition|proof)\}|emph\{Step \d)", line)
        if i not in blocked and (header or not line or start):
            finish()
        if header:
            section = header[1]
        if line or i in blocked:
            group.append(i)
    finish()
    need(len(rows) == 227, "Passage count")
    need([j for r in rows for j in r["fragments"]] == list(range(1,2314)), "Inline coverage")
    need(all(data[j-1]["last"] <= r["end"] for r in rows for j in r["fragments"]), "Split inline formula")
    tags = [t for r in rows for t in r["tags"]]
    need(len(tags) == len(set(tags)) == 341, "Passage cross-references")
    return rows


def passages():
    """Match the checked Lean signatures to passages. A text fragment alone is not a theorem."""
    rows = split_passages()
    src = (ROOT/"checks/Inline.lean").read_text(encoding="utf8")
    headers = list(re.finditer(r"^-- P(\d+) \[(\d+)-(\d+)\] (\S+) \((\d+)\)$",src,re.M))
    need(len(headers) == len(rows), "Passage headers")
    for j, (h, r) in enumerate(zip(headers, rows)):
        need((int(h[1]),int(h[2]),int(h[3]),int(h[5])) ==
             (r["id"],r["start"],r["end"],len(r["fragments"])), h[0])
        stop = headers[j+1].start() if j+1 < len(headers) else len(src)
        section = src[h.end():stop]
        names = re.findall(r"^#check ((?:StableHeat|Manuscript)\.\S+)$",section,re.M)
        note = re.search(r"^-- (.+)$",section,re.M)
        need(note and len(set(names)) == len(names), h[0])
        if not names:
            need(not r["fragments"] and not r["tags"] and h[4] in ("题录","文献","排版"), h[0])
        r.update(mode=h[4], note=note[1], declared=names, check_line=src.count("\n",0,h.start())+1)
    need(sum(not r["declared"] for r in rows) == 5, "Prose and layout entries")
    erratum = [r for r in rows if r["mode"] == "勘误"]
    need(len(erratum) == 1 and erratum[0]["start"] <= 2333 <= erratum[0]["end"], "Correction location")
    required = {"Manuscript.Replacement."+k for k in
                ("not_one","factor_one_iff","factor_four","necessary_factor","varying_spaces")}
    need(required <= set(erratum[0]["declared"]), "Correction proof index")
    return rows


def exact_targets(statements):
    """Cross-check all audited proof names with the locations of the independent declarations."""
    src = (ROOT/"checks/Audit.lean").read_text(encoding="utf8")
    pairs = re.search(r"def articleTargets : Array \(Name × Name\) := #\[(.*?)\]\n", src, re.S)
    need(pairs, "Missing theorem type audit")
    values = re.findall(r"\(\x60([\w.]+), \x60([\w.]+)\)", pairs[1])
    need(len(values) == len({p for _, p in values}) == 94, "Exact targets")
    proofs = {k for r in targets() for k in r["audited"]}
    need(all(p in proofs for _,p in values), "Missing proof in Numbered.lean")
    for spec, _ in values:
        need(spec.startswith("Manuscript."), "Unexpected type name")
    need(len(statements) == 33, "Independent statement module count")
    return values


def proof_source(path):
    """Supplementary source lint. The kernel-level audit is in Audit.lean."""
    raw = path.read_text(encoding="utf8")
    forbidden = (r"\b(sorry|admit|sorryAx|axiom|opaque|unsafe|native_decide|"
                 r"implemented_by|extern|elab|elab_rules|macro|macro_rules|"
                 r"syntax|run_cmd|run_tac|builtin_initialize|initialize)\b|"
                 r"(?m:^\s*partial\s+)|\bdecide\s*\+native\b|#eval\b|"
                 r"(?m:^\s*set_option (?!maxRecDepth |maxHeartbeats |synthInstance\.maxSize (?:512|1024)\b|synthInstance\.maxHeartbeats (?:90000|180000)\b|Elab\.async false))")
    if match := re.search(forbidden, raw):
        line = raw.count('\n', 0, match.start()) + 1
        raise SystemExit(f"Review {path}:{line} ({match.group()})")
    return raw


def independent_modules():
    """Verify the entire statement tree, starting at the combined proposition."""
    expected = set("""
    Specification ComparisonStatement MarginalStatement SpectralStatement
    LinearStatement DensityStatement GeometricStatement BothStatement
    JumpDefinitions JumpStatements HeatIdentityStatement CutLawStatement
    PrefixStatement GapStatement MixingStatement ScreeningStatement
    OrderedStatement SelectionScore QuantileStatement BandLawStatement
    GreedyStatement MassExpectation PackingStatement EnvelopeStatement
    AllStatements MaximalClause CorrectedStatement PrintedClause
    FixedScaleStatement ConcreteGapStatement SequenceGapStatement
    UniformCheckStatement SameDataStatement
    """.split())
    todo = ["SameDataStatement"]
    seen = set()
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        need(module in expected, "Non-statement import in standalone target " + module)
        seen.add(module)
        src = proof_source(ROOT / f"checks/{module}.lean")
        deps = re.findall(r"^import (\S+)\s*$", src, re.M)
        need(deps and len(deps) == len(re.findall(r"^import ", src, re.M)), module)
        for dep in deps:
            if dep.startswith("Mathlib."):
                continue
            need(dep.startswith("checks."), "Unexpected import " + dep)
            todo.append(dep[7:])
        need("StableHeat." not in src, "Proof library name in the statements " + module)
        need(not re.search(r"^\s*(lemma|theorem|example) ", src, re.M),
             "Proof declaration in statement module " + module)
    need(seen == expected, f"Missing standalone statement modules {expected-seen}")
    return seen


def targets():
    """Read the extra statement and proof names against the TeX environment sequence."""
    rows = numbered()
    src = proof_source(ROOT / "checks/Numbered.lean")
    headers = list(BLOCK.finditer(src))
    need([(h[1], h[2], int(h[3]), int(h[4])) for h in headers] ==
         [r[:4] for r in rows], "Mismatch in independent statement list")
    result = []
    for j, (h, row) in enumerate(zip(headers, rows)):
        end = headers[j+1].start() if j+1 < len(headers) else len(src)
        section = src[h.end():end]
        declared = re.findall(r"^#check ((?:Manuscript|StableHeat)\.\S+)$", section, re.M)
        audited = re.findall(r"^#print axioms ((?:Manuscript|StableHeat)\.\S+)$", section, re.M)
        stem = row[4] + row[0].replace(".", "")
        spec = "Solution" if row[0] == "1.1" else stem.capitalize()
        proof = {"1.1": "initial_value", "1.2": "main"}.get(row[0], stem)
        need(declared[:2] == ["Manuscript."+spec, "Manuscript."+proof] and
             audited and audited[0] == declared[1] and set(audited) <= set(declared), row)
        result.append(dict(number=row[0], label=row[1], start=row[2], end=row[3],
                           kind=row[4], declared=declared, audited=audited,
                           check_line=src.count("\n", 0, h.start())+1))
    return result


def inventory():
    files = [ROOT / "StableHeat.lean", *sorted((ROOT / "StableHeat").rglob("*.lean"))]
    modules = {}
    lines = 0
    for path in files:
        name = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        text = proof_source(path)
        lines += len(text.splitlines())
        links = re.findall(r"^import (\S+)\s*$", text, re.M)
        need(len(links) == len(re.findall(r"^import ", text, re.M)), name)
        need(all(i.startswith(("StableHeat.", "Mathlib.")) for i in links), name)
        modules[name] = {i for i in links if i.startswith("StableHeat.")}
    todo = ["StableHeat"]
    seen = set()
    while todo:
        m = todo.pop()
        need(m in modules, "Missing module " + m)
        if m not in seen:
            seen.add(m)
            todo.extend(modules[m])
    need(set(modules) == seen, f"Unreachable modules {set(modules)-seen}")
    need(len(modules) == 938, "Unexpected number of proof modules")
    supplementary = {p.stem for p in (ROOT / "checks").glob("*.lean")} - {"Audit", "Statements", "FormulaSignatures", "Displays", "Inline"}
    script = (ROOT / "verify.sh").read_text(encoding="utf8")
    module_order = re.search(r"^modules=\(([^)]+)\)$", script, re.M)[1].split()
    imports = (ROOT / "checks/Audit.lean").read_text(encoding="utf8")
    need(re.findall(r"^import checks\.(\w+)$", imports, re.M) == module_order,
         "Incomplete audit of supplementary imports")
    need(len(module_order) == 2783, "Wrong supplementary module count")
    need(set(module_order) == supplementary and len(module_order) == len(supplementary),
         "Missing supplementary modules in verification script")
    seen_aux = set()
    for file in [*module_order, "Statements", "FormulaSignatures", "Displays", "Inline"]:
        code = proof_source(ROOT / f"checks/{file}.lean")
        need(set(re.findall(r"^import checks\.(\w+)$", code, re.M)) <= seen_aux,
             "Wrong supplementary build order at " + file)
        seen_aux.add(file)
        if file in ("Displays","Inline","FormulaSignatures"):
            need(re.findall(r"^import checks\.(\w+)$", code, re.M) == module_order,
                 "The replay root must import all proof modules in order")
        if file == "Specification":
            imports = re.findall(r"^import (.*)$", code, re.M)
            need(imports and all(x.startswith("Mathlib.") for x in imports),
                 "The independent specification must import only mathlib")
            need("StableHeat." not in code, "Proof references in the independent specification")
    print(f"Supplementary modules including specification and contract = {len(supplementary)}")
    return files, lines


def locations(files):
    """Lean's own declaration coordinates are zero-based in the .ilean files."""
    index = {}
    for f in files:
        rel = f.relative_to(ROOT)
        name = ".".join(rel.with_suffix("").parts)
        need((BUILD / rel.with_suffix(".olean")).is_file(), "Missing .olean for " + name)
        ipath = BUILD / rel.with_suffix(".ilean")
        need(ipath.is_file(), "Missing .ilean for " + name)
        data = json.loads(ipath.read_bytes())
        need(data["module"] == name, "Mismatched .ilean " + name)
        for n, coords in data["decls"].items():
            index[n] = (str(rel), coords[4]+1, coords[0]+1, coords[2]+1)
    return index


def check_hashes(files):
    path = ROOT / "sources.sha256"
    expected = {str(p.relative_to(ROOT)) for p in files}
    expected.update(["lake-manifest.json", "lakefile.toml", "lean-toolchain", TEX, CORRECTED, "verify.sh"])
    for ext in ("*.lean", "*.py"):
        expected.update(str(f.relative_to(ROOT)) for f in (ROOT / "checks").glob(ext))
    manifest = {}
    for line in path.read_text(encoding="utf8").splitlines():
        hexdigest, name = line.split("  ", 1)
        need(name in expected and name not in manifest, "Unexpected checksum entry " + name)
        manifest[name] = hexdigest
    need(expected == manifest.keys(), f"Missing checksum entries {expected-manifest.keys()}")
    for name, value in manifest.items():
        need(digest(name) == value, "Checksum mismatch " + name)
    print(f"Source checksums matched = {len(manifest)}")


def check_logs(folder, rows):
    """Verify that Lean produced the complete ordered lists, with allowed axioms only."""
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for path in sorted((ROOT / "checks").glob("*.lean")):
        name = path.stem
        if name in ("Audit", "Specification"):
            continue
        src = (ROOT / f"checks/{name}.lean").read_text(encoding="utf8")
        log = (folder / f"{name}.txt").read_text(encoding="utf8")
        requested = re.findall(r"^#print axioms (\S+)$", src, re.M)
        got = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", log, re.M)
        need(requested and requested == [n for n, _ in got],
             "Missing or mismatched axiom output for " + name)
        for declaration, axioms in got:
            need({item.strip() for item in axioms.split(",")} <= allowed, "Unexpected axiom in " + declaration)
        if name == "Numbered":
            names = [n for r in targets() for n in r["declared"]]
            signatures = re.findall(r"^(?:Manuscript|StableHeat)\.[^\s{]+", log, re.M)
            need([n.rstrip(".") for n in signatures] == names, "Mismatched numbered signatures")
        if name == "FormulaSignatures":
            names = formula_entries()
            signatures = re.findall(r"^(?:StableHeat|Manuscript)\.[^\s{]+", log, re.M)
            need([n.rstrip(".") for n in signatures] == names, "Mismatched formula signatures")
        if name == "Displays":
            names = [n for r in displays() for n in r["declared"]]
            signatures = re.findall(r"^(?:StableHeat|Manuscript)\.[^\s{]+", log, re.M)
            need([n.rstrip(".") for n in signatures] == names, "Mismatched display signatures")
        if name == "Inline":
            names = [n for r in passages() for n in r["declared"]]
            signatures = re.findall(r"^(?:StableHeat|Manuscript)\.[^\s{]+", log, re.M)
            need([n.rstrip(".") for n in signatures] == names, "Mismatched passage signatures")
        if name == "Statements":
            names = [n for r in rows for n in r["declared"]]
            signatures = re.findall(r"^StableHeat\.[^\s{]+", log, re.M)
            need([n.rstrip(".") for n in signatures] == names, "Mismatched signature list")
        print(f"{name}: {len(got)} explicit axiom checks OK")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--built", action="store_true", help="also check compiled declaration locations")
    ap.add_argument("--hashes", action="store_true", help="also compare all inputs to sources.sha256")
    ap.add_argument('--logs', type=Path, help='directory containing fresh Lean logs')
    args = ap.parse_args()
    need((ROOT / "lean-toolchain").read_text().strip() == LEAN, "Unexpected toolchain")
    deps = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    need([p["rev"] for p in deps if p["name"] == "mathlib"] == [MATHLIB], "Unexpected mathlib")
    files, lines = inventory()
    rows = entries()
    correction()
    checks = [x for r in rows for x in r["declared"]]
    audits = [x for r in rows for x in r["audited"]]
    print(f"TeX SHA256 = {digest(TEX)}")
    print(f"Numbered environments matched = {len(rows)}")
    print(f"Project modules reachable from StableHeat = {len(files)}")
    print(f"Lines in proof library including comments and blanks = {lines}")
    print(f"#check commands = {len(checks)} ({len(set(checks))} distinct declarations)")
    print(f"#print axioms in Statements.lean = {len(audits)}")
    need(len(checks) == 291 and len(audits) == 77, "Changed verification coverage")
    statements = independent_modules()
    numbered_rows = targets()
    extras = [n for r in numbered_rows for n in r["declared"]]
    need(len(extras) == 338 and len(set(extras)) == 316, "Changed numbered correspondence")
    print(f"Standalone statement modules importing only mathlib and one another = {len(statements)}")
    print(f"Independent numbered targets = {len(numbered_rows)}, {len(extras)} #checks ({len(set(extras))} distinct)")
    pairs = exact_targets(statements)
    print(f"Proof names in the exact type audit = {len(pairs)}")
    forms = formula_entries()
    need(len(forms) == 679 and len(set(forms)) == 644, "Formula references")
    print(f"91 numbered equations and Table 1 matched = {len(forms)} #checks ({len(set(forms))} distinct)")
    ds = displays()
    unnumbered = [n for r in ds for n in r["declared"]]
    need(len(unnumbered) == 2208 and len(set(unnumbered)) == 2112, "Display coverage")
    print(f"Unnumbered displays matched = {len(ds)} (206 proof references, 41 definitions, 2 hypotheses)")
    print(f"Display #checks = {len(unnumbered)} ({len(set(unnumbered))} distinct declarations)")
    ps = passages()
    pc = [n for r in ps for n in r["declared"]]
    need(len(pc) == 2205 and len(set(pc)) == 2040, "Passage coverage")
    print(f"Passages matched = {len(ps)} (222 linked to Lean, 5 metadata, literature or layout)")
    print(f"Inline math fragments located = {sum(len(r['fragments']) for r in ps)}")
    print(f"Passage #checks = {len(pc)} ({len(set(pc))} distinct declarations)")
    if args.logs:
        check_logs(args.logs, rows)
    if args.hashes:
        check_hashes(files)
    if args.built:
        index = locations(files)
        need(all(x in index for x in checks), sorted(set(checks)-index.keys()))
        if args.logs:
            aux = [p for p in (ROOT/"checks").glob("*.lean")
                   if p.stem not in ("Audit", "Statements", "FormulaSignatures", "Displays", "Inline")]
            index.update(locations(aux))
            need(all(x in index for x in forms), sorted(set(forms)-index.keys()))
            need(all(x in index for x in extras), sorted(set(extras)-index.keys()))
            need(all(x in index for x in unnumbered), sorted(set(unnumbered)-index.keys()))
            need(all(x in index for x in pc), sorted(set(pc)-index.keys()))
            print(f"All {len(pc)} passage references found in compiler declaration data.")
            for spec, proof in pairs:
                need(Path(index[spec][0]).stem in statements, "Wrong statement origin " + spec)
                need(Path(index[proof][0]).stem not in statements, "Wrong proof origin " + proof)
            print(f"All {len(pairs)} audited theorem types originate in the independent specification.")
            print(f"All {len(unnumbered)} display references found in compiler declaration data.")
            for row in numbered_rows:
                decl, proof = row["declared"][:2]
                need(Path(index[decl][0]).stem in statements, "Not a standalone declaration " + decl)
                need(Path(index[proof][0]).stem not in statements, "Expected separate proof " + proof)
            print(f"All {len(extras)} standalone references found in compiler declaration data.")
            print(f"All {len(forms)} formula references found in compiler declaration data.")
        print(f"All {len(checks)} entries located in compiler-generated declaration data.")
    print("SOURCE AND INDEX CHECKS PASSED")


if __name__ == "__main__":
    main()

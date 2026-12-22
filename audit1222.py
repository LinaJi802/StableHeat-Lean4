#!/usr/bin/env python3
"""Check the pinned project sources and index stable_1222.tex by TeX label.

Run python audit1222.py ../stable_1222.tex with Python 3.10 or newer.
The TeX file is read as text. No TeX commands or Lean proofs are executed.
An index match only locates prior declarations. It cannot show that the
statement, proof or hypotheses have remained the same.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import importlib.util
import json
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OUT = ROOT / ".lake" / "verification"
TEX_HASH = "fe2de7c6d217e70aaea309a7084b4fb7b039335d5d5b99fd6d4833149ec542c6"
MANIFEST_HASH = "011ef8458f2427a57632c3abec7760b1892833242ccbc2d39779152cd5b8f668"
EXTRA = {
    "AlphaStableStep3.lean": "4dd1ab1e7ad721177bbd6cdb54726ba600131b5988c8a25b9c4cd86d3103e861",
    "RevisedConsistency.lean": "c27e9fd4a4c511948b1d7d792681acc81ab71a26554883e34537582ba9851906",
}
HEADER = re.compile(r"^-- ([\d.]+) ([\w:-]+) \[(\d+)-(\d+)\]$", re.M)
KINDS = "definition|theorem|proposition|lemma|corollary|remark"
LABEL = re.compile(r"\\label\{([^}]+)\}")
NOTES = {
    "def:solution": "新版要求初值几乎必然成立、左极限密度和 Schwartz 测试。参见 IsNoise、Revision.Weak 及 weak_iff。",
    "thm:main": "核对 Revision.theorem12、spectral_and_regimes。分离积分在 [1,3]，零初值单列。",
    "prop:marginal": "新版弱解下的条件公式与路径分布见 Revision.conditional_law。",
    "prop:analytic": "新增。2 处左连续及端点谱见 EndpointSpectrum1222.lean，19/10 处符号和唯一根见 Stable1222.lean。第 1515–1519 行无表号的 U、V 系数表见 AnalyticTable1222.lean。旧 2.14 对应本版 A.1。",
    "rem:gaussian-limit": "新增。参数极限见 Stable1222Limit.lean，二次谱见 EndpointSpectrum1222.lean，z²/2 归一化及正模态条件下的谱值等同见 Gaussian1222.lean。外部文献的条件对应需另查。",
    "prop:existence": "核对 Revision.regularization 及 Stable1222Step。第 1792–1808 行给出两次替换估计，首次用 Doob 极大不等式，系数吸收在大 O 中。",
    "prop:certificate": "从旧 2.14 移至 A.1。只涉及两个有理端点的符号，不是新版 2.14。",
    "spde": "新增标签。形式 SPDE，参照定义 1.1 的弱形式。",
    "L": "新增标签。形式噪声表示，参照 intensity、IsNoise 和 Integral。",
    "eq:spde": "测试类已调整，另查 Revision.EquationFor 和 weak_iff。",
    "eq:separation-times": "新增标签。分离概率积分严格为正的条件见 Revision.Apart。",
    "eq:wfm": "手工编号 (2.4a)。有界非负 Borel 测试的加权条件一阶矩见 Weighted1222.lean 中的 Z_solution、Z_unique、formula_2_4a。",
    "u:H-def": "新增标签。几何均值损失的定义，参照 GeometricStatement 中的 discrepancy。",
    "eq:shoot": "附录中的打靶方程。与同号命题 A.1 分开编号。",
    "tab:shots": "移入附录。该表保留全篇表号，数值核对另行执行。",
}


def require(ok, message):
    if not ok:
        raise SystemExit(f"FAILED - {message}")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit_base():
    inventory = ROOT / "sources.sha256"
    require(sha(inventory) == MANIFEST_HASH, "unexpected sources.sha256")
    manifest = {}
    for line in inventory.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        require(name not in manifest, f"duplicate source {name}")
        manifest[name] = digest
    scanner = ROOT / "checks/scan.py"
    require(sha(scanner) == manifest["checks/scan.py"], "unexpected checks/scan.py")
    spec = importlib.util.spec_from_file_location("stable1222_scan", scanner)
    scan = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(scan)
    for name in (scan.TEX, scan.CORRECTED):
        del manifest[name]
    project, lines = scan.inventory()
    statements = scan.independent_modules()
    expected = {p.relative_to(ROOT).as_posix() for p in project}
    for ext in ("*.lean", "*.py"):
        expected.update(p.relative_to(ROOT).as_posix() for p in (ROOT / "checks").glob(ext))
    expected.update(["verify.sh", "lake-manifest.json", "lakefile.toml", "lean-toolchain"])
    require(expected == manifest.keys(), f"manifest differs at {sorted(expected ^ manifest.keys())}")
    for name, digest in {**manifest, **EXTRA}.items():
        require(sha(ROOT / name) == digest, f"source checksum mismatch for {name}")
    lean = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    packages = json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]
    require(lean == scan.LEAN, "unexpected Lean pin")
    require([p["rev"] for p in packages if p["name"] == "mathlib"] == [scan.MATHLIB],
            "unexpected mathlib pin")
    audit = (ROOT / "checks/Audit.lean").read_text(encoding="utf-8")
    supplements = re.findall(r"^import checks\.(\w+)$", audit, re.M)
    # New modules are outside the legacy manifest. Record their actual content
    # and run the repository's source lint without claiming a checksum match.
    local = {}
    for p in sorted(ROOT.glob("*.lean")):
        if p.name not in manifest:
            scan.proof_source(p)
            if p.name not in EXTRA:
                local[p.name] = sha(p)
    return dict(base_files=len(manifest), extra_pins=EXTRA, core_modules=len(project),
                core_lines=lines, supplementary_modules=len(supplements),
                independent_modules=len(statements), lean_pin=lean, mathlib_pin=scan.MATHLIB,
                local_lean_sha256=local)


def legacy(file, statements):
    text = (ROOT / file).read_text(encoding="utf-8")
    headers = list(HEADER.finditer(text))
    entries = {}
    for i, h in enumerate(headers):
        end = headers[i+1].start() if i+1 < len(headers) else len(text)
        body = text[h.end():end]
        names = re.findall(r"^#check ((?:Manuscript|StableHeat)\.\S+)$", body, re.M)
        proofs = re.findall(r"^#print axioms (\S+)$", body, re.M) if statements else []
        require(h[2] not in entries and names, f"invalid header in {file} at {h[2]}")
        if statements:
            require(proofs and proofs[0] == names[1] and set(proofs) <= set(names),
                    f"unmatched proof references at {h[2]}")
        entries[h[2]] = dict(old_number=h[1], old_tex_start=h[3], old_tex_end=h[4],
                             old_index=file, index_line=text.count("\n", 0, h.start())+1,
                             old_main_proof=proofs[0] if proofs else "",
                             old_check_names=" | ".join(names))
    require(len(entries) == (25 if statements else 92), f"unexpected size of {file}")
    return entries


def numbered(tex, statements):
    # Theorem and equation counters are independent. A theorem can contain
    # several numbered displays, so match the two environment families separately.
    kinds = KINDS if statements else r"equation\*?|align|table"
    events = re.compile(r"\\appendix\b|\\section\{|\\begin\{(" + kinds +
                        r")\}(.*?)\\end\{\1\}", re.S)
    section = counter = tables = 0
    appendix = False
    rows = []
    for block in events.finditer(tex):
        if block[0] == r"\appendix":
            appendix, section = True, 0
            continue
        if block[0] == r"\section{":
            section, counter = section + 1, 0
            continue
        prefix = chr(64 + section) if appendix else str(section)
        kind, body = block.groups()
        first = tex.count("\n", 0, block.start()) + 1
        last = tex.count("\n", 0, block.end()-1) + 1
        if statements:
            # Only an immediately attached label belongs to the theorem.
            label = re.match(r"\s*(?:\[[^]]*\])?\s*\\label\{([^}]+)\}", body)
            require(label or kind == "remark", f"missing statement label at line {first}")
            labels = [label]
        else:
            labels = list(LABEL.finditer(body))
            count = 1
            if kind == "align":
                count = sum(not re.search(r"\\(?:notag|nonumber)\b", row)
                            for row in body.split(r"\\") if row.strip())
            require(len(labels) == count, f"missing display label at line {first}")
        for label in labels:
            if kind == "table":
                tables += 1
                number = str(tables)
            elif kind == "equation*":
                require(r"\tag{\theequation a}" in body, f"unexpected tag at line {first}")
                number = f"{prefix}.{counter}a"
            else:
                counter += 1
                number = f"{prefix}.{counter}"
            rows.append(dict(kind=kind, new_number=number, tex_start=first, tex_end=last,
                             label=label[1] if label else "",
                             label_line=first + body.count("\n", 0, label.start(1)) if label else ""))
    labels = [row["label"] for row in rows if row["label"]]
    require(len(set(labels)) == len(labels), "duplicate labels in manuscript")
    require(len(rows) == (28 if statements else 83), "incomplete environment scan")
    if not statements:
        require({r["label"]: r["new_number"] for r in rows
                 if r["kind"] in ("table", "equation*")} == {"tab:shots": "1", "eq:wfm": "2.4a"},
                "unexpected manual equation tag or table number")
    return rows


def write_map(name, rows, entries):
    found = set()
    for row in rows:
        key = row["label"]
        if key in entries:
            found.add(key)
            old = entries[key]
            row.update(old)
            status = "同标签，编号相同" if row["new_number"] == old["old_number"] else "同标签，编号变动"
        else:
            status = "旧索引无此标签" if key else "未标标签"
        row.update(status=status, note=NOTES.get(key, ""))
        if not key:
            require(row["kind"] == "remark" and row["new_number"] == "1.3", "unexpected unlabelled item")
            row["note"] = "本条备注没有独立标签。内层公式 eq:enclosure 见公式索引。"
    write_csv(name, rows)
    missing = [dict(label=key, **entry) for key, entry in entries.items() if key not in found]
    info = dict(total=len(rows), matched_labels=len(found), renumbered=sum(
        r.get("old_number", r["new_number"]) != r["new_number"] for r in rows),
        unmatched_new_labels=[r["label"] for r in rows if r["label"] and r["label"] not in found],
        unlabelled=[r["new_number"] for r in rows if not r["label"]],
        old_labels_absent=len(missing), kinds=dict(Counter(r["kind"] for r in rows)))
    return info, missing


def write_csv(name, rows):
    columns = dict.fromkeys(k for row in rows for k in row)
    with (OUT / f"stable1222-{name}.csv").open("w", encoding="utf-8-sig", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(columns))
        writer.writeheader()
        writer.writerows(rows)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("tex", type=Path, nargs="?", help="optional stable_1222.tex for the manuscript index")
    path = ap.parse_args().tex
    if path is None:
        info = dict(tex_sha256=None, manifest_sha256=MANIFEST_HASH, **audit_base())
        info["scope"] = "Code integrity and import order only. No manuscript or Lean compilation."
        result = json.dumps(info, ensure_ascii=False, indent=2)
        OUT.mkdir(parents=True, exist_ok=True)
        (OUT / "stable1222-audit.json").write_text(result + "\n", encoding="utf-8")
        print(result)
        return
    require(path.is_file(), f"missing manuscript: {path}")
    source = path.read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    require(digest == TEX_HASH, f"expected the original stable_1222.tex bytes, received SHA256 {digest}")
    tex = re.sub(r"(?<!\\)%[^\n]*", "", source.decode("utf-8-sig"))
    info = dict(tex_sha256=digest, manifest_sha256=MANIFEST_HASH, **audit_base())
    info["scope"] = "Source integrity, import order and label correspondence only. No Lean compilation."
    OUT.mkdir(parents=True, exist_ok=True)
    missing = []
    for name, file, statements in [("statements", "checks/Numbered.lean", True),
                                   ("formulas", "checks/FormulaSignatures.lean", False)]:
        rows = numbered(tex, statements)
        info[name], old = write_map(name, rows, legacy(file, statements))
        missing.extend(old)
    write_csv("unmatched-old", missing)
    result = json.dumps(info, ensure_ascii=False, indent=2)
    (OUT / "stable1222-audit.json").write_text(result + "\n", encoding="utf-8")
    print(result)


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    main()

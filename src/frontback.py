"""从 blocks_all.json 生成参考文献与索引（不翻译正文，只按体例重排）。"""
import json, os, re

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, ".."))
SRC = os.path.normpath(os.path.join(ROOT, "..", "tapl-typst", "build", "blocks_all.json"))
OUT = os.path.join(ROOT, "chapters")

def txt(runs):
    return "".join(r["t"] for r in runs)

def esc(s):
    out = []
    for ch in s:
        out.append("\\" + ch if ch in '\\#$*_`<>@~[]' else ch)
    return "".join(out).replace("//", "\\/\\/")

# 文献条目以「姓, 名」开头
ENTRY = re.compile(r"^[A-Z][A-Za-zÀ-ÿ'’\-]+,\s+[A-ZÀ-Þ]")

def main():
    blocks = json.load(open(SRC))
    refs = idx = None
    for i, b in enumerate(blocks):
        if b["type"] == "fronthead" and b["title"] == "References":
            refs = blocks[i + 1]
        if b["type"] == "fronthead" and b["title"] == "Index":
            idx = blocks[i + 1]

    entries, cur = [], []
    for line in refs["lines"]:
        text = " ".join(txt(c["runs"]) for c in line).strip()
        if not text:
            continue
        if ENTRY.match(text) and cur:
            entries.append(" ".join(cur))
            cur = [text]
        elif not cur:
            cur = [text]
        else:
            cur.append(text)
    if cur:
        entries.append(" ".join(cur))

    body = ['#import "../template.typ": *', '',
            '#fronthead([References], [参考文献])',
            '#block[',
            '  #set par(hanging-indent: 12pt, justify: false, leading: 0.45em)',
            '  #set text(size: 8.1pt)',
            '']
    for e in entries:
        body.append("  " + esc(e))
        body.append("")
    body.append("]")
    open(os.path.join(OUT, "references.typ"), "w").write("\n".join(body) + "\n")

    rows = []
    for line in idx["lines"]:
        cells = [txt(c["runs"]).strip() for c in line]
        cells = [c for c in cells if c]
        if not cells:
            continue
        while len(cells) < 2:
            cells.append("")
        rows.append("([" + "], [".join(esc(c) for c in cells) + "]),")
    ib = ['#import "../template.typ": *', '',
          '#fronthead([Index], [索引])',
          '#block[',
          '  #set text(size: 7.4pt)',
          '  #set par(justify: false, leading: 0.42em)',
          '  #grid(columns: (1fr, 1fr), column-gutter: 18pt, row-gutter: 1.1pt,',
          '    ..(']
    ib += ["      " + r for r in rows]
    ib += ['    ).flatten())', ']']
    open(os.path.join(OUT, "index.typ"), "w").write("\n".join(ib) + "\n")
    print("references:", len(entries), "entries")
    print("index rows:", len(rows))

if __name__ == "__main__":
    main()

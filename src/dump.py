"""Split blocks_all.json into per-chapter plain-text sources for translation.

Writes build/src/chNN.txt with explicit markers so a translator can see the
structure: paragraphs, headings, inference rules, displays, figures, code.
"""
import json, os, re

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, ".."))
SRC = os.path.join(ROOT, "..", "tapl-typst", "build", "blocks_all.json")
OUT = os.path.join(ROOT, "build", "src")
os.makedirs(OUT, exist_ok=True)

def txt(runs):
    return "".join(r["t"] for r in runs)

def cell(c):
    return txt(c["runs"])

def name_of(num):
    return ("ch%02d" % int(num)) if num.isdigit() else ("app" + num.lower())

def main():
    blocks = json.load(open(SRC))
    units, cur = [], []
    for b in blocks:
        if b["type"] in ("chapter", "part", "fronthead") and cur:
            units.append(cur); cur = [b]
        else:
            cur.append(b)
    if cur:
        units.append(cur)
    written = []
    for u in units:
        head = u[0]
        if head["type"] != "chapter":
            continue
        num = head["num"]
        name = name_of(num)
        lines = [f"# CHAPTER {num}: {head['title']}", ""]
        for x in u[1:]:
            t = x["type"]
            if t == "para":
                body = txt(x["runs"]).strip()
                if x.get("label"):
                    body = "[" + x["label"]["text"] + "] " + body
                lines.append(("    " if x.get("indent") else "") + body)
                lines.append("")
            elif t == "section":
                lines.append(f"## SECTION {x['num']} {x['title']}")
                lines.append("")
            elif t == "subsection":
                lines.append(f"### {x['num']} {x['title']}")
                lines.append("")
            elif t == "display":
                rows = [" | ".join(cell(c) for c in line) for line in x["lines"]]
                lines.append("[DISPLAY " + " ⏎ ".join(rows) + "]")
                lines.append("")
            elif t == "rule":
                pre = " ; ".join(" ‖ ".join(cell(c) for c in line) for line in x["premises"])
                con = " ; ".join(" ‖ ".join(cell(c) for c in line) for line in x["conclusion"])
                lines.append(f"[RULE {x.get('label') or ''}] premises: ({pre})  conclusion: ({con})")
                lines.append("")
            elif t == "figure":
                lines.append(f"[FIGURE {x['label']}: {x['caption']}  (image: {x['img']})]")
                lines.append("")
            elif t == "code":
                lines.append("[CODE]")
                for l in x["lines"]:
                    lines.append("    " + " " * l["indent"] + txt(l["runs"]))
                lines.append("[/CODE]")
                lines.append("")
        path = os.path.join(OUT, name + ".txt")
        open(path, "w").write("\n".join(lines) + "\n")
        written.append((name, len(lines)))
    print("wrote", len(written), "chapter sources")
    for n, c in written:
        print("  ", n, c, "lines")

if __name__ == "__main__":
    main()

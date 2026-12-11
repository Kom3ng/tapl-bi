"""装订：扫描 chapters/*.typ，生成 main.typ（扉页 + 目录 + 章节 include）。

章号排序：1..32，然后 A、B。目录页码用 <ch-N> 标签 + counter(page).at() 求得。
"""
import re, os, glob

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, ".."))
CH = os.path.join(ROOT, "chapters")

HEAD = re.compile(r'#chapter\(\s*"([^"]+)"\s*,\s*\[([^\]]*)\]\s*,\s*\[([^\]]*)\]\s*\)')
FRONT = re.compile(r'#fronthead\(\[([^\]]*)\]\s*,\s*\[([^\]]*)\]\)')

def key(num):
    return (0, int(num), "") if num.isdigit() else (1, 0, num.upper())

def scan():
    out = []
    for p in sorted(glob.glob(os.path.join(CH, "*.typ"))):
        src = open(p).read()
        m = HEAD.search(src)
        if not m:
            f = FRONT.search(src)
            if f:
                out.append(dict(path=os.path.basename(p), num="", en=f.group(1), zh=f.group(2),
                                label="fm-" + os.path.basename(p).split(".")[0], front=True))
            continue
        num, en, zh = m.group(1), m.group(2), m.group(3)
        out.append(dict(path=os.path.basename(p), num=num, en=en, zh=zh,
                        label="ch-" + num.lower()))
    out.sort(key=lambda d: (2, 0, "") if d.get("front") else key(d["num"]))
    return out

def main():
    chs = scan()
    lines = [
        '#import "template.typ": *',
        '#show: setup',
        '',
        '// ---------- 扉页 ----------',
        '#v(1fr)',
        '#align(center)[',
        '  #text(size: 22pt, weight: "medium")[Types and Programming Languages]',
        '  #v(8pt)',
        '  #text(font: cjk-font, size: 16pt, weight: "medium")[类型与程序设计语言]',
        '  #v(16pt)',
        '  #text(size: 10pt, fill: luma(60))[Benjamin C. Pierce]',
        ']',
        '#v(1fr)',
        '#align(center)[',
        '  #text(size: 9pt, fill: luma(70))[中英对照 · Typst 精排本]',
        '  #v(3pt)',
        '  #text(font: cjk-font, size: 8pt, fill: luma(110))[左栏英文原文，右栏中文译文；规则、语法与代码通栏排版]',
        ']',
        '#v(2fr)',
        '',
        '#pagebreak()',
        '#toc-head()',
    ]
    for c in chs:
        lines.append('#toc-row("%s", [%s], [%s], <%s>)' % (c["num"], c["en"], c["zh"], c["label"]))
    for c in chs:
        lines += ['', '#include "chapters/%s"' % c["path"], '<%s>' % c["label"]]
    open(os.path.join(ROOT, "main.typ"), "w").write("\n".join(lines) + "\n")
    print("main.typ:", len(chs), "chapters ->", ", ".join(c["num"] for c in chs))

if __name__ == "__main__":
    main()

"""Typeset the four Lean files verbatim (ReportLab, Python 3.10+).

Supply an installed TrueType monospace and a symbol fallback via the
environment variables LEAN_MONO and LEAN_SYMBOL if not using Windows.
Installed font binaries are never copied into the repository.
"""
from pathlib import Path
from os import environ
import re
from reportlab.pdfgen import canvas
from reportlab.lib.pagesizes import A4
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as fonts
from reportlab.pdfbase.ttfonts import TTFont

root = Path(__file__).resolve().parents[1]
target = root / 'paper/assets/lean-listings.pdf'
mono = environ.get('LEAN_MONO', 'C:/Windows/Fonts/consola.ttf')
symbol = environ.get('LEAN_SYMBOL', 'C:/Windows/Fonts/seguisym.ttf')
for name, path in [('Mono', mono), ('Symbols', symbol)]:
    fonts.registerFont(TTFont(name, path))
glyphs = {k: fonts.getFont(k).face.charToGlyph for k in ['Mono', 'Symbols']}
lines = {f.stem: f.read_text(encoding='utf-8-sig').splitlines()
         for f in (root / 'formal').glob('*.lean')}
order = [('LocalIndex', 1, 44), ('LocalIndex', 45, 99),
         ('TwistSeparation', 1, 43), ('TwistSeparation', 44, 82)]
assert all(len(lines[k]) == n for k, _, n in order[1::2])
W, H = A4
pdf = canvas.Canvas(str(target), pagesize=A4, invariant=True, pageCompression=1)
pdf.setTitle('Selected Lean 4 proofs')
pdf.setAuthor('tongxuanzhe')
ink, sea, grey, mid, pale = '#162D43', '#006960', '#50677A', '#9AAEB9', '#D4E1E3'
def txt(x, y, text, size=10, font='Helvetica', colour=ink, right=False):
    pdf.setFont(font, size)
    pdf.setFillColor(HexColor(colour))
    (pdf.drawRightString if right else pdf.drawString)(x, y, text)
def bar(y):
    pdf.setStrokeColor(HexColor(pale))
    pdf.setLineWidth(.6)
    pdf.line(48, y, W - 48, y)
def page(i, label, detail):
    txt(48, H-42, 'FORMAL APPENDIX     /     LEAN 4', 9, 'Helvetica-Bold', sea)
    txt(W-48, H-42, 'tongxuanzhe', 9, 'Helvetica', grey, True)
    bar(H-52)
    txt(48, H-80, label, 18, 'Helvetica-Bold')
    txt(48, H-99, detail, 9.8, 'Helvetica', grey)
    bar(52)
    txt(48, 34, 'Fields of definition and finite detection of local parameters', 9, 'Helvetica', grey)
    txt(W-48, 34, 'L' + str(i), 10, 'Helvetica-Bold', sea, True)
def line(y, n, s, comment=False):
    txt(64, y+.3, str(n), 7.4, 'Helvetica', mid, True)
    x = 78
    size = 8.8
    step = fonts.stringWidth('0', 'Mono', size)
    if not s: return
    assert x+len(s)*step < W-34, (s, len(s))
    colour = grey if comment else (sea if s.startswith(('theorem ', 'def ', 'structure ', 'namespace ', 'import ', '#print')) else ink)
    for seg in re.findall(r'[\x20-\x7e]+|[^\x20-\x7e]', s):
        name = 'Mono' if all(ord(c) in glyphs['Mono'] for c in seg) else 'Symbols'
        if not all(ord(c) in glyphs[name] for c in seg):
            raise ValueError('Uncovered character ' + seg)
        if name == 'Mono':
            txt(x, y, seg, size, name, colour)
        else:
            width = fonts.stringWidth(seg, name, size)
            pdf.saveState()
            pdf.translate(x, y)
            pdf.scale(min(1.0, step * 1.04 / width), 1)
            txt(0, 0, seg, size, name, colour)
            pdf.restoreState()
        x += len(seg)*step
descs = [
    'Semilinear iteration and the order of its determinant.',
    'Scalar return, cancellation of a common divisor, and restriction of scalars.',
    'Coefficients after rotation and the first nonzero term of a product.',
    'Uniqueness under rotation and the two polynomial comparisons.'
]
for i, (name, start, end) in enumerate(order, 1):
    page(i, name + '.lean', descs[i-1])
    comment = False
    for j in range(start, end+1):
        s = lines[name][j-1]
        if '/-' in s: comment = True
        line(H-124-(j-start)*11.63, j, s, comment)
        if '-/' in s: comment = False
    pdf.showPage()

page(5, 'Axiom audits', 'Both companion files and the complete dependency summaries from their recorded outputs.')
y = H-130
for name, log in [('LocalIndexAudit', 'IndexAx'), ('TwistSeparationAudit', 'RotationAx')]:
    txt(48, y, name + '.lean', 12, 'Helvetica-Bold')
    y -= 21
    for j, s in enumerate(lines[name], 1):
        line(y, j, s)
        y -= 12
    y -= 8
    texts = (root / ('formal/records/'+log+'.out')).read_text(encoding='utf-8-sig').splitlines()
    for s in texts:
        obj, ax = s.split(' depends on axioms: ')
        txt(78, y, obj.strip("'"), 8.5, 'Mono', ink)
        txt(W-48, y, ax, 8.5, 'Mono', sea, True)
        y -= 13
    y -= 29
bar(y+9)
txt(48, y-12, 'Reading the audit', 11.5, 'Helvetica-Bold')
for row in ['These lists report dependencies of the named declarations. The geometric hypotheses, the input',
            'valuations, monodromy, and the comparison theorems in the paper are outside these Lean files.',
            'In the archived source comments, (13642), (13654), and (13660) refer to the original proof notes.']:
    y -= 15
    txt(48, y-16, row, 9.7, 'Helvetica', grey)
assert y > 75
pdf.showPage()
pdf.save()
print(target.name, 5, 'pages')

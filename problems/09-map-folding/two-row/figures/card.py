"""Render a link preview and standalone diagram from the paper's Figure 1.

Uses pdfLaTeX, pypdfium2 and Pillow. Not needed to build the paper.
Run with the manuscript source and a fresh output directory as arguments.
"""
from pathlib import Path
import os
import subprocess
import sys
import pypdfium2 as pdf

source = Path(sys.argv[1]).read_text()
work = Path(sys.argv[2]).resolve()
work.mkdir()
styles = source[source.index(r'\definecolor'):source.index(r'\newtheorem')]
start = source.index(r'\begin{tikzpicture}')
end = source.index(r'\end{tikzpicture}',start) + len(r'\end{tikzpicture}')
figure = source[start:end]
assert '1110101111010' in figure and 'Page' in figure
preamble = r"""
\documentclass[10pt]{article}
\usepackage{amsmath,amssymb,tikz}
\usetikzlibrary{arrows.meta}
\definecolor{ivory}{RGB}{252,250,246}
\definecolor{ink}{RGB}{32,42,48}
\paperwidth=600bp
\paperheight=315bp
\pdfpagewidth=600bp
\pdfpageheight=315bp
\pagestyle{empty}
"""
body = r"""
\begin{document}
\newsavebox{\diagram}
\sbox{\diagram}{\resizebox{475bp}{!}{%FIGURE%}}
\pagecolor{ivory}\color{ink}
\begin{tikzpicture}[remember picture,overlay]
\node[anchor=north,font=\sffamily\bfseries\small,text=seam]
  at ([yshift=-14bp]current page.north) {TWO-ROW MAP FOLDING};
\node[anchor=north,font=\LARGE] at ([yshift=-30bp]current page.north)
  {\textbf{How five columns become one stack}};
\node at ([yshift=-11bp]current page.center) {\usebox{\diagram}};
\node[anchor=south,font=\sffamily\large] at ([yshift=14bp]current page.south)
  {Ten squares. Thirteen creases. No crossing on any page.};
\end{tikzpicture}
\null
\end{document}
"""
(work/'diagram.tex').write_text(preamble+styles+body.replace('%FIGURE%',figure))
env = dict(os.environ, TEXINPUTS='.'+os.pathsep, SOURCE_DATE_EPOCH='1798675200')
for _ in range(2):
    result = subprocess.run(['pdflatex','-no-shell-escape','-halt-on-error',
        '-interaction=nonstopmode','diagram.tex'], env=env, cwd=work,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(result.stdout.decode(errors='replace')[-1200:])
doc = pdf.PdfDocument(work/'diagram.pdf')
assert len(doc)==1
sheet = doc[0].render(scale=2).to_pil()
assert sheet.size==(1200,630), sheet.size
sheet.save(work/'pages.png')
print('Rendered Figure 1 in the link preview', sheet.size)

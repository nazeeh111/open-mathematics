# Figures in the reader’s guide

[Return to the guide](../guide.md) · [TikZ source](drawings.tex) · [Data checks](check.py)

The first drawing shows two meshes on the same five vertices. Dashed lines show hidden edges. The projection sends $(x,y,z)$ to $(x+y/4,z-3y/10)$. The arrows below the drawings mark the part of the walk that passes through the region.

The second drawing records the three end pairs in the nonagon example of [Section 7.1](../nonagon.pdf#page=19) and compares the two octagons in Sections 1.1 and 7.3. Solid dots on the octagons have odd degree on the sphere. Open dots have even degree.

From this directory, use Python 3.10 or later with the standard library to check the two meshes and the counts. To render the figures use pdfLaTeX with TikZ and Poppler’s pdftoppm.

~~~sh
python3 -B check.py
pdflatex -shell-restricted -halt-on-error drawings.tex
pdftoppm -scale-to 1400 -png drawings.pdf diagram
~~~

The first output is `exchange.png` and the second is `rims.png` after renaming `diagram-1.png` and `diagram-2.png`. Both figures are for the guide. The research papers each contain all their own diagrams.

The [third drawing](transition.png) compares the three projections in [Figure 11](../three-turns.pdf#page=28). Its [TikZ source](transition.tex) uses the same five planar positions and displays the minima from Proposition 8.1 and Corollary 8.2. The offset of vertex 12 is exaggerated. To verify the orientations of all ten triples against the rational data, check both replacement meshes and render the picture, use the following commands from this directory.

~~~sh
python3 -B ../three-turns/verify-example.py
pdflatex -shell-restricted -halt-on-error transition.tex
pdftoppm -scale-to 1600 -singlefile -png transition.pdf transition
~~~

The [enumeration programs](../three-turns/#reproduce-the-checks) test the minima and the counts. Checking a displayed walk alone establishes only the upper bound.

# yw's original series. Figures need pandoc-fignos (broken on pandoc >= 3.1).
FLAGS = --standalone -N --highlight-style=tango --filter pandoc-fignos
all: paper1.pdf paper1_5.pdf paper2.pdf paper2_5.pdf paper3.pdf
paper1.tex: paper1.md paper1.bib ; pandoc $< -o $@ $(FLAGS) --bibliography paper1.bib --biblatex
paper2.tex: paper2.md paper2.bib ; pandoc $< -o $@ $(FLAGS) --bibliography paper2.bib --biblatex
paper3.tex: paper3.md paper3.bib ; pandoc $< -o $@ $(FLAGS) --bibliography paper3.bib --biblatex
%.tex: %.md ; pandoc $< -o $@ $(FLAGS)
%.pdf: %.tex ; latexmk -pdf $< --halt-on-error

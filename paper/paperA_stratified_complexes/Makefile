FLAGS = --standalone -N --highlight-style=tango --lua-filter=../definition.lua -f markdown+fenced_divs
paperA.pdf: paperA.tex figures/lantern_tower_paper.png
	latexmk -pdf -interaction=nonstopmode paperA.tex
paperA.tex: paperA.md paperA.bib
	pandoc paperA.md -o paperA.tex $(FLAGS) --bibliography paperA.bib --biblatex
figures/lantern_tower_paper.png: figures/lantern_tower.py
	python3 figures/lantern_tower.py paper

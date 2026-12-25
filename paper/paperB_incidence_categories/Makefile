FLAGS = --standalone -N --highlight-style=tango --lua-filter=../definition.lua -f markdown+fenced_divs
paperB.pdf: paperB.tex
	latexmk -pdf -interaction=nonstopmode paperB.tex
paperB.tex: paperB.md
	pandoc paperB.md -o paperB.tex $(FLAGS)

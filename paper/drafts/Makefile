# Rewrite drafts that led to papers A and B. rewrite_master.md is the frozen pre-split master.
FLAGS = --standalone --biblatex -N --highlight-style=tango --lua-filter=../definition.lua -f markdown+fenced_divs
all: rewrite_master.pdf
%.tex: %.md ; pandoc $< -o $@ $(FLAGS)
%.pdf: %.tex ; latexmk -pdf $< --halt-on-error

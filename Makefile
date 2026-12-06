.PHONY: replay pdf check figures
replay: pdf check
figures:
	mkdir -p build
	MPLCONFIGDIR="$(CURDIR)/build/mpl" python3 -B figures.py
pdf: figures
	latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=build paper.tex
check:
	python3 -B check.py

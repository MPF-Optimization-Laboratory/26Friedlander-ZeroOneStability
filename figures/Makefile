# Typeset the paper's figures on their own and render them for the README.
# Needs a TeX distribution with pgfplots, latexmk, and poppler (pdftoppm,
# pdfseparate).  The figures plot the CSVs in data/ and compute nothing.
OUT   := build
NAMES := affine-center tolerance margin gap

all: render

$(OUT)/figures.pdf: figures.tex refs.tex style.tex $(addsuffix .tex,$(NAMES)) $(wildcard data/*)
	latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=$(OUT) -auxdir=$(OUT) figures.tex

# One PDF and one PNG per figure, in the order of NAMES (one page each).
render: $(OUT)/figures.pdf
	mkdir -p rendered
	pdfseparate $(OUT)/figures.pdf $(OUT)/page-%d.pdf
	i=1; for n in $(NAMES); do \
	  cp $(OUT)/page-$$i.pdf rendered/$$n.pdf; \
	  pdftoppm -png -r 200 -singlefile rendered/$$n.pdf rendered/$$n; \
	  i=$$((i+1)); \
	done

.PHONY: all render

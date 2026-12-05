# Data for the paper's figures.  Each script reads its cached results from
# data/ and never recomputes them unless told to (`make force`).  The scripts
# write CSVs to figs/; `make` then copies them to ../figures/data/, which the
# figure sources in ../figures/ plot.
UV = uv run

all: fig5 fig6 fig7 fig8 sync

figs:
	mkdir -p figs

# Gaussian assignment maxima Y_n (normalization of the radius).
fig5_yn: | figs
	$(UV) fig5_yn.py

# Radii of the seeded instances; prints the coverage table.
fig5: fig5_yn | figs
	$(UV) fig5_margin.py

# Radius against n (reads the fig5 cache).
fig6: fig5 | figs
	$(UV) fig6_tolerance.py

# Radius survival functions across base costs.
fig7: fig5 | figs
	$(UV) fig7_bases.py

# Optimality gap and gap-to-radius ratio.
fig8: fig6 | figs
	$(UV) fig8_gap.py

# Leader-line anchors and end-label heights for the figure sources.
anchors: fig6 fig7 fig8
	python3 -I fig_anchors.py

# Copy the plot data to the figures folder.
sync: anchors
	cp figs/fig6_band.csv figs/fig6_curves.csv figs/fig7_bases.csv \
	   figs/fig7_floor_bands.csv figs/fig7_floor_steps.csv \
	   figs/fig8_window.csv figs/anchors.tex ../figures/data/

# Each script's own checks against brute-force enumeration.
selftest:
	$(UV) fig5_yn.py --selftest
	$(UV) fig5_margin.py --selftest
	$(UV) fig6_tolerance.py --selftest
	$(UV) fig7_bases.py --selftest
	$(UV) fig8_gap.py --selftest

# Recompute every cache from the random seeds.  Slow.
force: | figs
	$(UV) fig5_yn.py --force
	$(UV) fig5_margin.py --force
	$(UV) fig7_bases.py --force
	$(UV) fig8_gap.py --force
	$(MAKE) all

.PHONY: all fig5_yn fig5 fig6 fig7 fig8 anchors sync selftest force

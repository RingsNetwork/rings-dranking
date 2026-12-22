PATH := $(HOME)/.elan/bin:$(PATH)

.PHONY: lean pdf sim clean

lean:
	lake build

pdf:
	cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error dranking.tex

sim:
	python3 sim/dranking_sim.py

clean:
	cd paper && latexmk -C

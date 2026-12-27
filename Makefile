.PHONY: all paper proofs verify certificates
all: paper proofs verify

paper:
	cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex
	cd paper && bibtex main
	cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex
	cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex
	! grep -E 'undefined references|undefined citations|Overfull|LaTeX Warning' paper/main.log

proofs:
	cd lean && lake build
	cd lean && lake env lean audit.lean > audit.log
	python3 -B verify/check_audit.py

verify:
	python3 -B verify/check_simplex_small_J.py
	python3 -B verify/check_simplex_four.py
	python3 -B verify/check_simplex_mixed.py
	python3 -B verify/construct.py

certificates:
	python3 -B verify/generate_certificates.py
	python3 -B verify/generate_example.py

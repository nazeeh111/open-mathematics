PYTHON ?= python3
PDF_PYTHON ?= $(PYTHON)
CXX = clang++
CXXFLAGS = -std=c++17 -O3 -Wall -Wextra -ffp-contract=off
export OPENBLAS_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1
export OMP_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
export PYTHONUNBUFFERED=1
PROGRAMS = bridge_strip flow seam rim avoid_all ward_search words frontier triangle parity strip patch field loops spherical
.PHONY: all check test stored audit lab paper signs patterns sides integer dynamics
all: $(addprefix build/,$(PROGRAMS))
build/%: src/%.cpp
	mkdir -p build
	$(CXX) $(CXXFLAGS) $< -o $@
build/rim: src/loops.cpp
build/words: src/sides.hpp
build/bridge_strip build/seam build/rim build/avoid_all build/words build/frontier build/triangle build/strip build/field build/loops: src/basis.hpp
audit: all
	$(PYTHON) -B src/audit.py --quick --high
	node lab/test.mjs
stored:
	$(PYTHON) -B src/audit.py
check: all
	$(PYTHON) -B src/audit.py --quick
test: check
	node lab/test.mjs
signs:
	$(PYTHON) -B src/ward_exact.py | diff - results/ward_bounds.csv
	$(PYTHON) -B src/ward_four.py | diff - results/ward_four.json
dynamics: build/flow
	$(PYTHON) -B src/flow_discover.py | diff - results/flow_laws.json
	$(PYTHON) -B src/flow_predict.py | diff - results/flow_forecasts.csv
	$(PYTHON) -B src/flow_measure.py | diff - results/flow.csv
	$(PYTHON) -B src/flow_jump.py | diff - results/flow_jump.json
	$(PYTHON) -B src/check_flow.py
sides:
	$(PYTHON) -B src/check_sides.py
integer: build/seam
	$(PYTHON) -B src/seam.py | diff - results/seam.csv
	$(PYTHON) -B src/seam_check.py | diff - results/seam_bounds.csv
	$(PYTHON) -B src/side_proof.py | diff - results/side_obstruction.json
patterns:
	$(PYTHON) -B src/check_words.py
lab:
	$(PYTHON) -B src/lab.py
	node lab/test.mjs
paper: lab
	$(PDF_PYTHON) -B src/figures.py
	$(PDF_PYTHON) -B src/cover.py
	sh src/typeset.sh continuum onearc ordered slopes laws length order stability signs main
	$(PDF_PYTHON) -B src/pdfcheck.py figures continuum onearc ordered slopes laws length order stability signs main
	cp tmp/pdfs/continuum.pdf output/pdf/nesting-fields.pdf
	cp tmp/pdfs/onearc.pdf output/pdf/common-loops.pdf
	cp tmp/pdfs/laws.pdf output/pdf/critical-laws.pdf
	cp tmp/pdfs/ordered.pdf output/pdf/ordered-walks.pdf
	cp tmp/pdfs/slopes.pdf output/pdf/bridge-slopes.pdf
	cp tmp/pdfs/length.pdf output/pdf/side-length.pdf
	cp tmp/pdfs/order.pdf output/pdf/boundary-order.pdf
	cp tmp/pdfs/stability.pdf output/pdf/endpoint-stability.pdf
	cp tmp/pdfs/signs.pdf output/pdf/finite-restriction.pdf
	cp tmp/pdfs/main.pdf output/pdf/critical-transport.pdf

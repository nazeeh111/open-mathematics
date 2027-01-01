PYTHON ?= python3
PDF_PYTHON ?= $(PYTHON)
CXX = clang++
CXXFLAGS = -std=c++17 -O3 -Wall -Wextra -ffp-contract=off
export OPENBLAS_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1
export OMP_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
export PYTHONUNBUFFERED=1
PROGRAMS = arch_paths bridge_strip flow seam rim avoid_all ward_search words frontier triangle parity strip patch field loops spherical
.PHONY: all check test stored audit lab paper signs patterns sides integer dynamics layers bridges levels position
all: $(addprefix build/,$(PROGRAMS))
build/%: src/%.cpp
	mkdir -p build
	$(CXX) $(CXXFLAGS) $< -o $@
build/rim: src/loops.cpp
build/arch_paths build/bridge_strip: src/strip_columns.hpp src/basis.hpp
build/words: src/sides.hpp
build/seam build/rim build/avoid_all build/words build/frontier build/triangle build/strip build/field build/loops: src/basis.hpp
audit: all position
	$(PYTHON) -B src/audit.py --quick --high
	$(PYTHON) -B src/check_levels.py
	node lab/test.mjs
	node lab/test_seams.mjs
	node lab/test_levels.mjs
stored:
	$(PYTHON) -B src/audit.py
check: all
	$(PYTHON) -B src/audit.py --quick
test: check
	node lab/test.mjs
	node lab/test_seams.mjs
	node lab/test_levels.mjs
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
	$(PYTHON) -B src/seams.py
	$(PYTHON) -B src/levels_lab.py
	node lab/test.mjs
	node lab/test_seams.mjs
	node lab/test_levels.mjs
layers:
	$(PYTHON) -B src/layer_walk.py | diff - results/layer_readings.csv
	$(PYTHON) -B src/layer_predict.py | diff - results/layer_predictions.csv
	$(PYTHON) -B src/layer_certificate.py | diff - results/layer_bounds.csv
	$(PYTHON) -B src/layer_check.py
	$(PYTHON) -B src/layer_scale.py | diff - results/layer_scale.csv
	$(PYTHON) -B src/forty_eight.py
bridges: build/bridge_strip
	$(PYTHON) -B src/check_strip.py
	$(PYTHON) -B src/strip_check_paths.py
	$(PYTHON) -B src/strip_bounds.py | diff - results/strip_bounds.csv
	$(PYTHON) -B src/strip_score.py | diff - results/strip_scores.csv
	$(PYTHON) -B src/renewal.py | diff - results/renewal.csv
position:
	$(PYTHON) -B src/position_obstruction.py
levels:
	$(PYTHON) -B src/check_levels.py
	$(PYTHON) -B src/check_level_input.py
	node lab/test_levels.mjs
paper: lab
	$(PDF_PYTHON) -B src/figures.py
	$(PDF_PYTHON) -B src/level_images.py
	$(PDF_PYTHON) -B src/cover.py
	sh src/typeset.sh edge layers ratio continuum onearc ordered slopes laws length order stability signs main
	$(PDF_PYTHON) -B src/pdfcheck.py figures edge layers ratio continuum onearc ordered slopes laws length order stability signs main
	cp tmp/pdfs/edge.pdf output/pdf/strip-universality.pdf
	cp tmp/pdfs/layers.pdf output/pdf/layered-magnets.pdf
	cp tmp/pdfs/ratio.pdf output/pdf/lattice-bridges.pdf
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

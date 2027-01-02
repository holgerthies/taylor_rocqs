# the extracted solver. It needs the library (make in the repository root) and zarith
RQ = rocq c -w -extraction-opaque-accessed -R ../theories TR -R ../benchmarks TRBenchmarks -R . TRExtraction
main: solver.ml main.ml
	ocamlfind ocamlopt -package zarith,unix -linkpkg -inline 200 -w -a solver.mli solver.ml main.ml -o main
solver.ml: extract.v systems.v ../theories/solver/streaming.vo ../theories/solver/output.vo ../theories/solver/complex_solver.vo ../benchmarks/testsystems.vo
	$(RQ) systems.v
	$(RQ) extract.v
clean:
	rm -f main solver.ml solver.mli *.cm* *.o *.vo* *.glob .*.aux
.PHONY: clean

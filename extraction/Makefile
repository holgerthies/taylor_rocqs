# the extracted solver; needs the library (make in the repository root) and zarith
RQ = rocq c -R ../theories TR -R . TRExtraction
main: solver.ml main.ml
	ocamlfind ocamlopt -package zarith,unix -linkpkg -inline 200 -w -a solver.mli solver.ml main.ml -o main
solver.ml: extract.v systems.v ../theories/balls/ballrun.vo ../theories/examples/testsystems.vo
	$(RQ) systems.v
	$(RQ) extract.v
exact: exact.v exact_main.ml ../theories/solver/trajectory.vo ../theories/examples/testsystems.vo
	$(RQ) exact.v
	ocamlfind ocamlopt -package zarith,unix -linkpkg -inline 200 -w -a exact.mli exact.ml exact_main.ml -o exact
clean:
	rm -f main solver.ml solver.mli exact exact.ml exact.mli bench_*.txt *.cm* *.o *.vo* *.glob .*.aux
.PHONY: clean

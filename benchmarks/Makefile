# the exact runs of exact.v, extracted to OCaml; needs the library and zarith
exact: exact.v exact_main.ml ../theories/solver/trajectory.vo ../theories/solver/real_solver.vo ../theories/examples/testsystems.vo
	rocq c -w -extraction-opaque-accessed -R ../theories TR exact.v
	ocamlfind ocamlopt -package zarith,unix -linkpkg -inline 200 -w -a exact.mli exact.ml exact_main.ml -o exact
clean:
	rm -f exact exact.ml exact.mli *.cm* *.o *.vo* *.glob .*.aux
.PHONY: clean

From Stdlib Require Import Extraction.
Require Import systems.
Set Extraction Output Directory ".".
Extraction "solver.ml" systems.systems systems.constants.

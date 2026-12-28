(* exact_main SYSTEM METHOD STEPS K: times the approximation with precision 2^-K, where
   SYSTEM is exp, ric or osc and METHOD is cauchy, ball or solver;
   short computations are repeated for at least 0.2 seconds, and the average time is printed *)
module Big = struct module Z = Z end
open Exact
let () =
  let (cauchy, ball), solver = match Sys.argv.(1) with
    | "exp" -> exp_exact | "ric" -> ric_exact | "osc" -> osc_exact | s -> failwith s in
  let f = match Sys.argv.(2) with
    | "cauchy" -> (fun n k -> Some (cauchy n k)) | "ball" -> (fun n k -> Some (ball n k)) | "solver" -> solver | s -> failwith s in
  let n = int_of_string Sys.argv.(3) and k = int_of_string Sys.argv.(4) in
  let t0 = Unix.gettimeofday () in
  let rec repeat i =
    let r = f n k in
    let t = Unix.gettimeofday () -. t0 in
    if t < 0.2 then repeat (i + 1) else (r, t /. float i) in
  let r, t = repeat 1 in
  let q = match r with Some q -> q | None -> failwith "a step is too large, or the radius is larger than 2^-K" in
  Printf.printf "%-4s %-7s steps %d  precision 2^-%-3d %.6f  %.9f s\n" Sys.argv.(1) Sys.argv.(2) n k
    (Big.Z.to_float q.qnum /. Big.Z.to_float q.qden) t

(* Runs the extracted ball solver.

     main run SYSTEM ORDER PRECISION J TIME [EVERY]
       steps of size 2^-J h_max at a fixed order and precision until TIME and prints every EVERY-th point for plot/plot.py
     main bench SYSTEM ORDER TIME STEPS WMAX
       times the run of choose_steps, as endpoint_row in Rocq, and prints the number of
         attempts, the final precision, the number of steps, the time reached and the final balls
     main digits CONSTANT N
       times the computation of N digits of a constant, and prints them

   TIME is a rational such as 5/8. *)
module Big = struct module Z = Z module Q = Q module List = List module String = String end
open Solver
open Big
let z = Z.of_int
let now = Unix.gettimeofday
let find n = try List.find (fun s -> s.name = n) systems with Not_found ->
  failwith ("systems: " ^ String.concat " " (List.map (fun s -> s.name) systems))

let bin x = (if Z.sign x < 0 then "-" else "") ^ Z.format "%b" (Z.abs x)

let run sys n w j tend every =
  let t0 = now () in
  (* times are integers in units 2^-w, since every step 2^-k has k <= w *)
  let one = Z.shift_left Z.one w in
  let time_of t = Q.to_float (Q.make t one) in
  let s = (find sys).solver_of n (z w) (z j) in
  Printf.eprintf "%s: order %d, precision %d, derivatives %.1fs\n%!" sys n w (now () -. t0);
  let tend = Z.cdiv (Z.shift_left (Q.num tend) w) (Q.den tend) in
  let print t y =
    print_endline (String.concat " " (List.map bin (t :: one :: s.row y))) in
  let radius y =
    let rec go = function _ :: r :: l -> max (Z.to_float r /. 2. ** float w) (go l) | _ -> 0. in go (s.row y) in
  let report i t y = Printf.eprintf "%d steps, t = %.4f, radius %.1e, %.1fs\n%!" i (time_of t) (radius y) (now () -. t0) in
  Printf.printf "%s %s %s\n" (bin (z w)) (bin (z s.nparts)) (bin (z every));
  let last = ref (now ()) in
  let rec go i t y =
    let fin = Z.geq t tend in
    if fin || i mod every = 0 then print t y;
    if now () -. !last > 10. then (last := now (); report i t y);
    if fin then report i t y
    else match s.next y with
      | Some (k, y') -> go (i + 1) (Z.add t (Z.shift_left Z.one (w - Z.to_int k))) y'
      | None -> print t y; report i t y; prerr_endline "no further step" in
  go 0 Z.zero s.init

(* short runs are repeated for at least 0.2 seconds, and the average time is printed *)
let bench sys n tend k wmax =
  let qt = { qnum = Q.num tend; qden = Q.den tend } in
  let t0 = now () in
  let rec repeat i =
    let r = (find sys).endpoint_of n qt k (z wmax) in
    let t = now () -. t0 in
    if t < 0.2 then repeat (i + 1) else (r, i, t /. float i) in
  let ((((a, w), k'), t), l), runs, sec = repeat 1 in
  Printf.printf "%s N=%d T=%s wmax=%d: %.9fs, average of %d runs\n  = (%d, %s, %d, %s/%s, [%s])\n%!" sys n (Q.to_string tend) wmax
    sec runs a (Z.to_string w) k' (Z.to_string t.qnum) (Z.to_string t.qden)
    (String.concat "; " (List.map (fun (c, r) -> Z.to_string c ^ ", " ^ Z.to_string r) l))

(* prints the interval from a / 10^n to b / 10^n as these two integers *)
let digits name n =
  let f = try List.assoc name constants with Not_found ->
    failwith ("constants: " ^ String.concat " " (List.map fst constants)) in
  let t0 = now () in
  let rec repeat i =
    let r = f n in
    let t = now () -. t0 in
    if t < 0.2 then repeat (i + 1) else (r, i, t /. float i) in
  let (a, b), runs, sec = repeat 1 in
  Printf.printf "%s, %d digits: %.9fs, average of %d runs\n  = %s %s\n%!" name n sec runs (Z.to_string a.qnum) (Z.to_string b.qnum)

let () =
  let i = int_of_string in
  match List.tl (Array.to_list Sys.argv) with
  | "run" :: s :: n :: w :: j :: t :: r -> run s (i n) (i w) (i j) (Q.of_string t) (match r with e :: _ -> i e | [] -> 1)
  | ["bench"; s; n; t; k; w] -> bench s (i n) (Q.of_string t) (i k) (i w)
  | ["digits"; s; n] -> digits s (i n)
  | _ -> prerr_endline "usage: main run SYSTEM ORDER PRECISION J TIME [EVERY]\n       main bench SYSTEM ORDER TIME STEPS WMAX\n       main digits CONSTANT N"; exit 2

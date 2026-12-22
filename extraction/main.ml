(* Runs the extracted ball solver.

     main run SYSTEM ORDER PRECISION GUARD0 GUARD1 TIME [EVERY]
       steps at a fixed precision until TIME and prints every EVERY-th point for plot/plot.py;
       a step of size h has truncation error at most h 2^-g, where g goes from GUARD0 to GUARD1
     main bench SYSTEM ORDER TIME STEPS WMAX
       times the run of choose_steps, as endpoint_row in Rocq

   TIME is a rational such as 5/8. *)
module Big = struct module Z = Z module Q = Q module List = List module String = String end
open Solver
open Big
let z = Z.of_int
let now = Unix.gettimeofday
let find n = try List.find (fun s -> s.name = n) systems with Not_found ->
  failwith ("systems: " ^ String.concat " " (List.map (fun s -> s.name) systems))

let bin x = (if Z.sign x < 0 then "-" else "") ^ Z.format "%b" (Z.abs x)

let run sys n w g0 g1 tend every =
  let t0 = now () in
  (* times are integers in units 2^-w, since every step 2^-k has k <= w *)
  let one = Z.shift_left Z.one w in
  let time_of t = Q.to_float (Q.make t one) in
  let s = (find sys).solver_of n (z w) in
  Printf.eprintf "%s: order %d, precision %d, derivatives %.1fs\n%!" sys n w (now () -. t0);
  let tend = Z.cdiv (Z.shift_left (Q.num tend) w) (Q.den tend) in
  let print t y =
    print_endline (String.concat " " (List.map bin (t :: one :: s.row y))) in
  let radius y =
    let rec go = function _ :: r :: _ :: l -> max (Z.to_float r /. 2. ** float w) (go l) | _ -> 0. in go (s.row y) in
  let report i t y = Printf.eprintf "%d steps, t = %.4f, radius %.1e, %.1fs\n%!" i (time_of t) (radius y) (now () -. t0) in
  Printf.printf "%s %s %s\n" (bin (z w)) (bin (z s.nparts)) (bin (z every));
  let last = ref (now ()) in
  let rec go i t y =
    let fin = Z.geq t tend in
    if fin || i mod every = 0 then print t y;
    if now () -. !last > 10. then (last := now (); report i t y);
    if fin then report i t y
    else match s.next (z (g0 + int_of_float (float (g1 - g0) *. Q.to_float (Q.make t tend)))) y with
      | Some (k, y') -> go (i + 1) (Z.add t (Z.shift_left Z.one (w - Z.to_int k))) y'
      | None -> print t y; report i t y; prerr_endline "no further step" in
  go 0 Z.zero s.init

let bench sys n tend k wmax =
  let t0 = now () in
  let (((w, k'), t), l) = (find sys).endpoint_of n { qnum = Q.num tend; qden = Q.den tend } k (z wmax) in
  let t2 = now () in
  Printf.printf "%s N=%d T=%s wmax=%d: run %.4fs\n  = (%s, %d, %s/%s, [%s])\n%!" sys n (Q.to_string tend) wmax
    (t2 -. t0) (Z.to_string w) k' (Z.to_string t.qnum) (Z.to_string t.qden)
    (String.concat "; " (List.map (fun (c, r) -> Z.to_string c ^ ", " ^ Z.to_string r) l))

let () =
  let i = int_of_string in
  match List.tl (Array.to_list Sys.argv) with
  | "run" :: s :: n :: w :: g :: g' :: t :: r -> run s (i n) (i w) (i g) (i g') (Q.of_string t) (match r with e :: _ -> i e | [] -> 1)
  | ["bench"; s; n; t; k; w] -> bench s (i n) (Q.of_string t) (i k) (i w)
  | _ -> prerr_endline "usage: main run SYSTEM ORDER PRECISION GUARD0 GUARD1 TIME [EVERY]\n       main bench SYSTEM ORDER TIME STEPS WMAX"; exit 2

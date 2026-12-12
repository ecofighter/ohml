(** Probabilistic test runner.

    Run with: dune exec test/probabilistic/run.exe

    These tests may take longer due to:
    - Statistical verification requiring many runs
    - QCheck generating many random test cases *)

(* Fixed CI seed: the Born-rule sampling in [lib/quantum.ml] draws from the
   global [Random] state, so pinning it here makes every statistical
   acceptance/rejection in this suite reproducible run to run. *)
let () = Random.init 20260701

let () =
  Alcotest.run "OHML Probabilistic Tests"
    (List.concat
       [
         Probabilistic_tests.Test_measurement.suites;
         Probabilistic_tests.Test_properties.suites;
         Probabilistic_tests.Test_staged.suites;
         Probabilistic_tests.Test_gallery_distributions.suites;
       ])

(** Integration test runner.

    Run with: dune exec test/integration/run.exe *)

let () =
  Alcotest.run "OHML Integration Tests"
    (List.concat
       [
         Integration_tests.Test_pipeline.suites;
         Integration_tests.Test_known_outcomes.suites;
         Integration_tests.Test_gallery.suites;
         Integration_tests.Test_staging_discriminators.suites;
         Integration_tests.Test_gallery_code_values.suites;
         Integration_tests.Test_staging_order.suites;
         Integration_tests.Test_rejected.suites;
       ])

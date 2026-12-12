(** Unit test runner.

    Aggregates all unit tests and runs them. Run with: dune runtest (default) or
    dune exec test/unit/run_unit_tests.exe *)

let () =
  Alcotest.run "OHML Unit Tests"
    (List.concat
       [
         Unit_tests.Test_quantum.suites;
         Unit_tests.Test_typing.suites;
         Unit_tests.Test_eval.suites;
         Unit_tests.Test_lexer.suites;
         Unit_tests.Test_parser.suites;
         Unit_tests.Test_fresh.suites;
         Unit_tests.Test_syntax.suites;
         Unit_tests.Test_ty.suites;
         Unit_tests.Test_incremental_parser.suites;
         Unit_tests.Test_quantum_resolved.suites;
         Unit_tests.Test_backend.suites;
         Unit_tests.Test_openqasm_ast.suites;
         Unit_tests.Test_openqasm_compiler.suites;
         Unit_tests.Test_openqasm_printer.suites;
         Unit_tests.Test_alpha.suites;
         Unit_tests.Test_desugar.suites;
         Unit_tests.Test_rename.suites;
         Unit_tests.Test_anf.suites;
         Unit_tests.Test_subst.suites;
         Unit_tests.Test_region_shapes.suites;
         Unit_tests.Test_prim_eval.suites;
         Unit_tests.Test_vm.suites;
         Unit_tests.Test_typing_predicates.suites;
       ])

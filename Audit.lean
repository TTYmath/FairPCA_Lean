import FairPCA
import Lean.Util.CollectAxioms

/-! Inspect each theorem in every project module, including private and generated
declarations. Ordinary hypotheses are visible in the statements below. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut modules := 0
  let mut allAxioms : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`FairPCA).isPrefixOf mod do continue
    modules := modules + 1
    for name in data.constNames do
      let some ci := env.find? name | continue
      if ci.isAxiom then throwError "Added axiom {name}"
      unless ci.isTheorem do continue
      count := count + 1
      let axs ← collectAxioms name
      for ax in axs do
        unless allowed.contains ax do throwError "Unexpected dependency {ax} in {name}"
        allAxioms := allAxioms.insert ax
  if count == 0 then throwError "No theorem declarations found"
  logInfo m!"Checked {count} theorems across {modules} project modules including generated and private declarations."
  logInfo m!"Axiom dependencies {allAxioms.toArray.qsort Name.lt}"

-- The public conclusions and the definitions underlying their hypotheses.
#check FairPCA.Complexity.theorem1
#check FairPCA.Complexity.theorem1_length
#check FairPCA.Complexity.fairPCA_time
#check FairPCA.Complexity.fairPCA_explicit
#print FairPCA.Complexity.Size
#print FairPCA.Complexity.Size.total
#print FairPCA.InputBounds
#print FairPCA.Perturb.RatBits
#print FairPCA.Machine.Multitape.Writes
#print FairPCA.OutputSpec
#print axioms FairPCA.Complexity.theorem1
#print axioms FairPCA.Complexity.theorem1_length
#print axioms FairPCA.Complexity.fairPCA_time
#print axioms FairPCA.Complexity.fairPCA_explicit

-- Fixed-dimensional real feasibility and the uniform recursion.
#check FairPCA.Machine.Uniform.Grid.fixed_dimensional_feasibility
#check FairPCA.Machine.Uniform.Grid.nonempty_solver
#check FairPCA.Lift.tests_degree
#print axioms FairPCA.Machine.Uniform.Grid.fixed_dimensional_feasibility
#print axioms FairPCA.Machine.Uniform.Grid.nonempty_solver
#print axioms FairPCA.Machine.Uniform.RecSigns.projection_time
#print axioms FairPCA.Machine.Uniform.RecSigns.answers_spec
#print axioms FairPCA.Machine.Uniform.RecSigns.answers_fast
#print axioms FairPCA.Machine.Uniform.RecSigns.build_access
#print axioms FairPCA.Machine.Uniform.RecSigns.solver_of_projection
#print axioms FairPCA.Machine.Uniform.RecSigns.reads
#print axioms FairPCA.Machine.Uniform.RecSigns.enumerate
#print axioms FairPCA.Machine.Uniform.Fast.loopRelation
#print axioms FairPCA.Machine.Uniform.Rapid.uniform
#print axioms FairPCA.Machine.Uniform.Marked.sam_fast
#print axioms FairPCA.Machine.Uniform.Marked.qry_fast
#print axioms FairPCA.Machine.Uniform.Marked.pick_fast
#print axioms FairPCA.Projection.Marked.signature
#print axioms FairPCA.Lift.tests_rapid
#print axioms FairPCA.Lift.decode_spec
#print axioms FairPCA.Lift.decode_fast

-- Earlier correctness, size, and reduction results.
#check FairPCA.optimize_correct
#check FairPCA.optimizeSparse_correct
#check FairPCA.theorem1_output
#check FairPCA.fairPCA_correct
#check FairPCA.theorem1_spectral
#print axioms FairPCA.theorem1_output
#print axioms FairPCA.optimizeSparse_correct
#print axioms FairPCA.fairPCA_correct
#print axioms FairPCA.theorem1_spectral
#print axioms FairPCA.Perturb.objective_rank_window_explicit
#print axioms FairPCA.Perturb.bounded_dyadic_minor
#print axioms FairPCA.spectral_structure_of_second_order
#print axioms FairPCA.correction_coordinates_of_rank
#print axioms FairPCA.corrected_filter_rank
#print axioms FairPCA.queries_le
#print axioms FairPCA.bisectionCharge_le
#print axioms FairPCA.volume_stable_of_rank

#check FairPCA.Complexity.Problem.polynomial_output
#check FairPCA.Complexity.Problem.correct_of_decision
#check FairPCA.Complexity.polynomial_time_of_programs
#print axioms FairPCA.Complexity.Problem.polynomial_output
#print axioms FairPCA.Complexity.Problem.correct_of_decision
#print axioms FairPCA.Complexity.polynomial_time_of_programs
#print axioms FairPCA.Complexity.controller
#print axioms FairPCA.quadratic_multiplier
#print axioms FairPCA.Complexity.Problem.penalty_witness
#print axioms FairPCA.Complexity.Problem.box
#print axioms FairPCA.Complexity.Problem.exponent_cost_poly
#print axioms FairPCA.Complexity.Problem.recovery_actual_poly
#print axioms FairPCA.Small.decides_iff_scalar
#print axioms FairPCA.Small.compressed_systems
#print axioms FairPCA.Plan.driver_writes
#print axioms FairPCA.Perturb.chooseExponent_minor
#print axioms FairPCA.Perturb.quantitative_filter_bounds
#print axioms FairPCA.Complexity.window_poly
#print axioms FairPCA.Complexity.Problem.header_unique

/- Earlier sparse reduction and its two machine hypotheses. -/
#check FairPCA.Complexity.polynomial_query_reduction
#check FairPCA.Complexity.fairPCA_polynomial_output
#check FairPCA.Complexity.Problem.coefficient_bits_poly
#check FairPCA.Complexity.Problem.all_batches_poly
#check FairPCA.Complexity.polynomial_time_of_machines
#print FairPCA.Complexity.DataMachines
#print FairPCA.Complexity.FeasibilityMachine
#print axioms FairPCA.Complexity.polynomial_query_reduction
#print axioms FairPCA.Complexity.fairPCA_polynomial_output
#print axioms FairPCA.Complexity.polynomial_output_all_ranks
#print axioms FairPCA.Complexity.Problem.coefficient_bits_poly
#print axioms FairPCA.Complexity.Problem.all_batches_poly
#print axioms FairPCA.Complexity.Problem.recovery_bit_charge_poly
#print axioms FairPCA.Complexity.Problem.batch_decides
#print axioms FairPCA.Complexity.Problem.polynomial_systems
#print axioms FairPCA.Complexity.Problem.all_questions_poly
#print axioms FairPCA.Complexity.Problem.correct_of_systems
#print axioms FairPCA.Complexity.Problem.filter_word_poly
#print axioms FairPCA.Complexity.Problem.decision_iff_systems
#print axioms FairPCA.Complexity.polynomial_time_of_machines
#print axioms FairPCA.Complexity.polynomial_time_of_programs_length
#print axioms FairPCA.Systems.Batch.unique
#print axioms FairPCA.Systems.Block.encode_unique
#print axioms FairPCA.BinaryCells.division_round
#print axioms FairPCA.Small.decides_iff_cleared
#print axioms FairPCA.Small.paramsEquiv
#print axioms FairPCA.Small.chartVars_le
#print axioms FairPCA.Complexity.reorder

-- Intermediate reductions using a grid feasibility machine.
#print FairPCA.Machine.Uniform.Grid.Solver
#check FairPCA.Machine.Uniform.prepare_machine
#check FairPCA.Complexity.finish_machine
#check FairPCA.Machine.Uniform.QueryData.assemble
#check FairPCA.Complexity.polynomial_time_all_of_grid
#check FairPCA.Complexity.fairPCA_time_of_grid
#check FairPCA.Machine.Uniform.Grid.nonempty_solver_one
#check FairPCA.Critical.pattern_count
#check FairPCA.Projection.sat_iff
#print FairPCA.Projection.Data
#print axioms FairPCA.Machine.determinant_machine
#print axioms FairPCA.Machine.Uniform.prepare_machine
#print axioms FairPCA.Reply.view_search
#print axioms FairPCA.Complexity.Stage.query_machine
#print axioms FairPCA.Complexity.finish_machine
#print axioms FairPCA.Machine.Uniform.ReadHeader.exponent
#print axioms FairPCA.Machine.Uniform.Grid.samples_inj
#print axioms FairPCA.Machine.Uniform.QueryData.assemble
#print axioms FairPCA.Machine.Uniform.existsChart
#print axioms FairPCA.Complexity.programs_of_grid
#print axioms FairPCA.Complexity.polynomial_time_all_of_grid
#print axioms FairPCA.Complexity.fairPCA_time_of_grid
#print axioms FairPCA.Hermite.signature_matrix
#print axioms FairPCA.Machine.Uniform.hermite_machine
#print axioms FairPCA.Machine.Uniform.signature_machine
#print axioms FairPCA.Machine.Uniform.Grid.moments_machine
#print axioms FairPCA.Machine.Uniform.Signs.compute_fast
#print axioms FairPCA.Machine.Uniform.Grid.nonempty_solver_one
#print axioms FairPCA.Sample.match_signs
#print axioms FairPCA.Critical.pattern_count
#print axioms FairPCA.Sample.fixed_signature_queries
#print axioms FairPCA.Machine.Uniform.Signs.fiber_fast
#print axioms FairPCA.Projection.step_rows_bound
#print axioms FairPCA.Projection.sat_iff

-- Sign projection in arbitrary dimension. The test count excludes degree and height.
#check FairPCA.Projection.candidate_tests_degree
#check FairPCA.Projection.recover_product
#print FairPCA.Projection.widthCap
#check FairPCA.Projection.projection_width
#check FairPCA.Projection.projection_step_width
#check FairPCA.Projection.sat_iff_patterns
#print axioms FairPCA.Projection.profile_count
#print axioms FairPCA.Projection.recover_product
#print axioms FairPCA.Projection.local_signature_tests
#print axioms FairPCA.Projection.projection_width
#print axioms FairPCA.Projection.projection_step_width
#print axioms FairPCA.Projection.patterns_exact
#print axioms FairPCA.Projection.sat_iff_patterns

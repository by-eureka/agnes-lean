import Proofs
import Lean.Util.CollectAxioms

open Lean Elab Command

-- Preserve the authored declarations even if elaborator-generated names change.
private def knownComplete : Array Name := #[
  ``AGNES.Adapted.add,
  ``AGNES.Adapted.const,
  ``AGNES.Adapted.smul,
  ``AGNES.Adapted.sub,
  ``AGNES.Gdist_nonneg,
  ``AGNES.Ggrad_nonneg,
  ``AGNES.Gnoise_nonneg,
  ``AGNES.Gval_eq,
  ``AGNES.affineShift_convex,
  ``AGNES.affineShift_self,
  ``AGNES.affineShift_smooth,
  ``AGNES.agnes_formulations_equiv,
  ``AGNES.agnes_reparam_invariant,
  ``AGNES.amgm_sq,
  ``AGNES.decay_from_momentum,
  ``AGNES.descent_endpoint_convex,
  ``AGNES.gd_convex,
  ``AGNES.gd_cross,
  ``AGNES.gd_dist_step,
  ``AGNES.gd_lyapunov_step,
  ``AGNES.gd_moment_cross,
  ``AGNES.gd_moment_sq,
  ``AGNES.gd_one_step,
  ``AGNES.gd_pl_convergence,
  ``AGNES.gd_pl_integrated,
  ``AGNES.gd_unbiased_cross,
  ``AGNES.gd_val_step,
  ``AGNES.grad_eq_zero_of_smooth_min,
  ``AGNES.grad_xstar_eq_zero,
  ``AGNES.inner_grad_sub_nonneg,
  ``AGNES.integrable_inner,
  ``AGNES.integrable_norm_sq_lin,
  ``AGNES.integrable_norm_sq_sub,
  ``AGNES.integrable_sub_const_sq,
  ``AGNES.integrable_sub_sq_run,
  ``AGNES.integrable_wvec_sq,
  ``AGNES.le_value_sub,
  ``AGNES.lemma24_last_iterate,
  ``AGNES.lipschitz_of_smooth_convex,
  ``AGNES.lyap_arith,
  ``AGNES.mass_zero_counterexample,
  ``AGNES.moment_cross,
  ``AGNES.moment_sq,
  ``AGNES.norm_grad_sq_le,
  ``AGNES.norm_smul_sq,
  ``AGNES.one_step_decrease,
  ``AGNES.pl_of_strong_convex,
  ``AGNES.remark19_alpha_zero,
  ``AGNES.shifted_bound,
  ``AGNES.thm18_quadratic_nonneg,
  ``AGNES.thm3_a0_four,
  ``AGNES.value_sub_le,
  ``AGNES.wvec_step,
  ``AGNES.wvec_step_pt
]

-- These obligations may use sorryAx until their proofs are completed.
private def knownUnfinished : Array Name := #[
  ``AGNES.agnes_convex,
  ``AGNES.agnes_convex_n0,
  ``AGNES.agnes_no_minimizer,
  ``AGNES.agnes_nonconvex,
  ``AGNES.agnes_nonconvex_printed,
  ``AGNES.agnes_strong_convex,
  ``AGNES.agnes_strong_convex_main,
  ``AGNES.corollary5_almost_sure,
  ``AGNES.gd_convex_min,
  ``AGNES.gd_pl_iterates,
  ``AGNES.lemma8_noise_intensity,
  ``AGNES.lyapunov_step,
  ``AGNES.nag_convex,
  ``AGNES.nag_strong_convex,
  ``AGNES.remark6_batching,
  ``AGNES.thm4_parameters
]

private def permittedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames.zip env.header.moduleData
  let declarations := modules.flatMap fun (moduleName, data) =>
    if (`Proofs).isPrefixOf moduleName then
      data.constants.filterMap fun info => if info.isTheorem then some info.name else none
    else #[]
  for name in knownComplete ++ knownUnfinished do
    unless declarations.contains name do
      logError m!"{name} is missing from the Proofs theorem declarations"
  let mut unfinished : Nat := 0
  for name in declarations.qsort Name.quickLt do
    let axioms ← collectAxioms name
    if axioms.contains ``sorryAx then
      unfinished := unfinished + 1
      unless knownUnfinished.contains name do
        logError m!"{name} has a new dependency on sorryAx"
    let unexpected := axioms.filter fun axiomName =>
      axiomName != ``sorryAx && !permittedAxioms.contains axiomName
    unless unexpected.isEmpty do
      logError m!"{name} depends on unexpected axioms {unexpected.toList}"
  logInfo m!"Audited {declarations.size} compiled theorems, {unfinished} unfinished"

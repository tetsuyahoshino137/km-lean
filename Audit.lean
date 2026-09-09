import KM
import Lean.Util.CollectAxioms

/-! Audit both axes: recursive axiom dependencies AND declared assumptions.
No `sorryAx` or project-specific axiom is allowed. The theorem types printed
here must still be read to identify unproved mathematical premises. -/
open Lean Elab Command

elab "#audit_km" : command => do
  let env ← getEnv
  let decls := env.constants.toList.filter fun (name, info) =>
    name.toString.startsWith "KM." && info.isTheorem
  let decls := decls.mergeSort fun a b => Name.lt a.1 b.1
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in decls do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed transitive axiom {ax} in {name}"
    logInfo m!"THEOREM {name}\nTYPE {info.type}\nAXIOMS {axioms.toList}\n"
  logInfo m!"AUDIT PASSED: {decls.length} theorem declarations; all transitive axioms are standard foundations. This does not discharge hypotheses shown in TYPE."

#audit_km

-- Inspect the statements and mathematical structures as well as their axioms.
#print KM.Elaboration
#print KM.Elaboration.IsNormal
#print KM.Elaboration.IsBNE
#print KM.Elaboration.outcomeMass
#print KM.Elaboration.outcomeDiameter
#print KM.KMRobust
#print KM.OutcomeDeterminacy
#print KM.PaperActionHypothesis
#print KM.gameMatrix
#print KM.Geometry.RowLabel
#print KM.Geometry.exceptionalSet
#print KM.exceptionalGames
#print KM.MainTheoremStatement
#print KM.CorollaryStatement
#print KM.SelectionLimitProperty
#print brouwer_fixed_point
#print axioms brouwer_fixed_point
#print KM.FeedbackExistence.continuous_evaluation_equilibrium
#check KM.Elaboration.bne_exists_of_paper_actions
#check KM.finite_construction_with_bne
#print KM.Geometry.DirectBeliefCorrectionAt
#print KM.Geometry.DirectBeliefCorrectionStatement
#print KM.Circuit.GateEvaluation
#check KM.Circuit.exists_robust_expression
#print KM.actual_time_agent_completion
#print KM.TimeAgentFeedback.IsFeedbackEquilibrium
#print KM.TimeAgentFeedback.feedback
#print KM.TimeAgentPayoff.opponentBelief
#check KM.TimeAgentPayoff.exists_fixed_extension_all_finite_problems
#print KM.Analysis.feedbackDrift
#check KM.Analysis.feedbackDrift_lipschitz
#check KM.Analysis.heatC1_c1Norm_sub_tendsto_zero
#check KM.Geometry.directBeliefCorrectionStatement_proved
#print axioms KM.Geometry.directBeliefCorrectionStatement_proved
#check KM.Analysis.heatC1_uniformContinuous_time
#check KM.TimeAgentDynamics.feedback_equilibrium_discrete_system
#check KM.GoodTypeCorrection.generic_fixed_extension_good_type_corrections
#check KM.GateNetwork.exists_small_network
#check KM.Analysis.heatBCF_fderiv_norm_le
#check KM.Analysis.singular_volterra_bound
#check KM.Analysis.singular_volterra_bound_on
#check KM.Analysis.value_gradient_lt_fixed_radius_on
#check KM.ManyGateNetwork.exists_small_network
#check KM.Analysis.spatial_noise_taylor_bound
#check KM.Analysis.mean_spatial_noise_taylor_bound

#check KM.Analysis.IsMildSolution
#check KM.Analysis.exists_local_mildSolution
#check KM.Analysis.conditional_one_step_consistency_on
#check KM.Analysis.adapted_one_step_consistency_on

#check KM.ProbeNetwork.exists_small_network
#check KM.ConditionalComparison.actual_feedback_full_comparison
#check KM.Analysis.exists_unique_global_mildSolution
#check KM.Analysis.GenericSmoothing.heat_third_holder_variance

#print KM.Analysis.GlobalParabolicBounds
#check KM.Analysis.exists_global_classical_mildSolution
#print axioms KM.Analysis.exists_global_classical_mildSolution
#check KM.ProbeNetwork.exists_uniform_scalar_network
#print KM.actual_time_agent_limits_of_uniform_numerators

#print KM.Analysis.ParabolicTransport.smooth_payoff_feedback_concentration
#print axioms KM.Analysis.ParabolicTransport.smooth_payoff_feedback_concentration
#print KM.QuantileActuator.exists_uniform_actuator
#print axioms KM.QuantileActuator.exists_uniform_actuator
#print KM.FeedbackIdealScores.generic_fixed_extension_ideal_scores
#print axioms KM.FeedbackIdealScores.generic_fixed_extension_ideal_scores
#check KM.SubsingletonPlayers.mainTheoremStatement_subsingleton
#print axioms KM.SubsingletonPlayers.mainTheoremStatement_subsingleton
#check KM.RealizationMassAccounting.actual_noise_outputMass_bound

#print KM.actual_time_agent_completion_from_uniform_numerators
#print axioms KM.actual_time_agent_completion_from_uniform_numerators
#print KM.choose_main_parameters
#print axioms KM.choose_main_parameters
#check KM.OriginalStateDecomposition.full_outcome_decomposition
#print axioms KM.OriginalStateDecomposition.full_outcome_decomposition

-- Final instantiated construction and final exact manuscript targets.
#print KM.FeedbackRealization.exists_noise_feedback_realization
#print axioms KM.FeedbackRealization.exists_noise_feedback_realization
#print KM.outcome_determinacy
#print axioms KM.outcome_determinacy
#print KM.mainTheoremStatement_proved
#print axioms KM.mainTheoremStatement_proved
#print KM.corollaryStatement_proved
#print axioms KM.corollaryStatement_proved
#check KM.exceptionalGames_null
#print axioms KM.exceptionalGames_null

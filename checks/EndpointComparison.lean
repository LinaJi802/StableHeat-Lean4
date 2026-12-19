import checks.EndpointMass

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open StableHeat.SPDE Jump Physical
variable {a h x y τ T s ξ B C H L b k ε t r z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  (q : Jump.Tune)

lemma distance_expression (P : Measure Ω)
    (T) (X Y : SPDE.Path Ω) (s h) :
    distance T P X Y s h =
      ∫ w, (∫ x, omega T (s+h) x * |M h x (X s w)-M h x (Y s w)|) ∂P := by
  unfold distance normAt normPair
  simp_rw [weighted]
  rfl

theorem terminal_comparison (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hT : 0 ≤ T) (hb : b ∈ Ioc (0:ℝ) 1) (hh : h ∈ Ioc 0 b) :
    distance T P X Y T b ≤ distance T P X Y T h ∧
    distance T P X Y T h ≤ score q T P X Y T h + q.δ*(∫ x, ‖SPDE.ψ x‖) := by
  refine ⟨distance_contract hx hy hT hh.1 hh.2 (by linarith [hb.2]),?_⟩
  obtain ⟨hi,he⟩ := Physical.score_eq q T hx hy hT hh.1
  have hn := (distance_budget T hx hy hT hh.1).int
  rw [he]
  have hc : Integrable (fun _ => q.δ*(∫ x, ‖SPDE.ψ x‖)) P := integrable_const _
  exact (integral_mono hn (hi.add hc) (fun w =>
    norm_compare_exact q X Y hT hh.1 (add_le_add le_rfl (hh.2.trans hb.2)) w)).trans_eq
      (by rw [integral_add' hi hc,integral_const,probReal_univ,one_smul])

end Details

end Manuscript

#print axioms Manuscript.Details.distance_expression
#print axioms Manuscript.Details.terminal_comparison


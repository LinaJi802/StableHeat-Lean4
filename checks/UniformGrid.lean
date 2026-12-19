import checks.TailProjection

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}

lemma split_budget (hε : 0 < ε) :
    ENNReal.ofReal (ε/2) + ENNReal.ofReal (16*(ε/32)) = ENNReal.ofReal ε := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem grid_limit (hm : Measurable f) (hf : Integrable f)
    (hs : ∀ z ∉ band T, f z = 0) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ r, ‖r‖ ≤ step l → gridCost T l r f ≤ ENNReal.ofReal ε := by
  let Q : Measure Unit := Measure.dirac ()
  have : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hv := one_variation (P := Q) hf (by positivity : 0 < ε/32)
  filter_upwards [lost_small hf (half_pos hε),neigh_eventually hv step_limit] with l hl he r hr
  have hx := mean_grid (P := Q) (U := fun _ => f) (hm.comp measurable_snd)
    (ae_of_all _ fun _ => hf) (fun _ => hs) hr (by positivity) he
  simp only [lintegral_const,measure_univ,mul_one] at hx
  exact hx.trans ((add_le_add hl le_rfl).trans_eq (split_budget hε))

theorem uniform_grid [IsProbabilityMeasure P] (R : Rain a P ℱ)
    (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T) (μ : SPDE.State) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ d > 0, ∀ r, ‖r‖ ≤ step l →
      (∫⁻ w, gridCost T l r (padded T (R.field d μ) w) ∂P) ≤ ENNReal.ofReal ε := by
  have hv := common_modulus R ha hT μ (by positivity : 0 < ε/32)
  have ht := (tail_zero (heatBox_budget hT μ).int).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [ht,neigh_eventually hv step_limit] with l hl he d hd r hr
  have hx := mean_grid (padded_meas T (R.field_pred d μ)) (regular_integrable R ha hd μ T)
    (fun _ _ hz => indicator_of_notMem hz _) hr (show 0 ≤ ε/32 by positivity)
    (fun e he' => he e he' d hd)
  have ht' := (lost_expectation R ha hd μ hT l).trans (ENNReal.ofReal_le_ofReal (le_of_lt hl))
  exact hx.trans ((add_le_add ht' le_rfl).trans_eq (split_budget hε))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.grid_limit
#print axioms Manuscript.Mesh.uniform_grid


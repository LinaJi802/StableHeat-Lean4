import checks.SummableSelection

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
variable {X Y : Joint.Lone T}
variable {δ : ℝ} {F : Ω → Lone T}
variable {κ : ℕ → ℕ}

omit m in
lemma selected_convergence (w : Ω) (hs : Summable (fun n => ‖F w - delayed (κ n) (F w)‖)) :
    ∀ᵐ z ∂strip T, Tendsto
      (fun n => Joint.panel (historyAverage (κ n) F) w z) atTop (𝓝 (F w z)) := by
  let Y (n) := F w - delayed (κ n) (F w)
  have hh : ∀ᵐ z ∂strip T, Summable (fun n => ‖Y n z‖) :=
    summable_sections (Y := fun n => ⇑(Y n)) (fun n => L1.integrable_coeFn _)
      (by simpa only [← L1.norm_eq_integral_norm] using (show Summable (fun n => ‖Y n‖) from hs))
  filter_upwards [hh,ae_all_iff.mpr (fun n => historyAverage_ae (κ n) F w),
    ae_all_iff.mpr (fun n => Lp.coeFn_sub (F w) (delayed (κ n) (F w)))] with z hz hu hv
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine hz.tendsto_atTop_zero.congr' (Eventually.of_forall fun n => ?_)
  change ‖(F w - delayed (κ n) (F w)) z‖ = ‖Joint.panel (historyAverage (κ n) F) w z - F w z‖
  rw [hv n,Pi.sub_apply,hu n,norm_sub_rev]

def selectedField (κ : ℕ → ℕ) (F : Ω → Lone T) : SPDE.Density Ω :=
  fun t w x => liminf (fun n => historyAverage (κ n) F t w x) atTop

lemma selected_predictable (hp : PastField ℱ F) (κ) :
    SPDE.Predictable ℱ (selectedField κ F) := by
  let _ := SPDE.pred ℱ
  exact Measurable.liminf (fun n => show Measurable
    (fun p : (ℝ × Ω) × ℝ => historyAverage (κ n) F p.1.1 p.1.2 p.2) from
      historyAverage_pred hp _)

theorem predictable_version (hp : PastField ℱ F)
    (hm : Measurable F) (hi : Integrable (fun w => ‖F w‖) P) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ SPDE.Predictable ℱ (selectedField κ F) ∧
      ∀ᵐ w ∂P, ∀ᵐ z ∂strip T,
        Tendsto (fun n => Joint.panel (historyAverage (κ n) F) w z) atTop (𝓝 (F w z)) ∧
        Joint.panel (selectedField κ F) w z = F w z := by
  obtain ⟨κ,hκ,hs⟩ := summable_selection hm hi
  exact ⟨κ,hκ,selected_predictable hp κ,hs.mono fun w hw =>
    (selected_convergence w hw).mono fun z hz => ⟨hz,hz.liminf_eq⟩⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.selected_convergence
#print axioms Manuscript.Mesh.selected_predictable
#print axioms Manuscript.Mesh.predictable_version


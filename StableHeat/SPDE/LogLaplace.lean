import StableHeat.SPDE.Increment
import StableHeat.SPDE.Reverse
import StableHeat.SPDE.Unstop

/-! The conditional log-Laplace identity for bounded continuous initial data. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set Filter MeasureTheory Topology Heat Poisson
variable {f : ℝ → ℝ} {a s t : ℝ} {u F : Surface}

lemma Duhamel.to_curve (d : Duhamel u F) (hu : Field u) (hF : Field F)
    (hn : ∀ t x, 0 ≤ u t x) (T : ℝ) (n : ℕ) :
    Curve T (reverse T (smoothen (eta n) u))
      (reverse T (forcing (smoothen (eta n) u) (smoothen (eta n) F))) := by
  have he := eta_test n
  have hf := hu.smooth he
  have hg := hF.smooth he
  have hl : Field (Lap (smoothen (eta n) u)) := by
    rw [hu.smooth_lap he]
    exact hu.smooth he.lap_test
  have hh := (hl.force hg).turn T
  refine ⟨((hf.turn T).regular T),hh.regular T,(hl.turn T).regular T,
    fun r _ => he.mollify_smooth (hu.bb _),fun r _ y => ?_,fun s _ t ht μ => ?_⟩
  · exact integral_nonneg fun z => mul_nonneg (eta_nn _ _) (hn _ _)
  · exact (hf.turn T).evaluate hh (hl.reverse_primitive hg
      (fun _ hp => d.mollified hu hF he hp) ht.1 ht.2) μ

def Duhamel.to_backward (d : Duhamel u (power a u)) (hu : Field u)
    (ha : 0 ≤ a) (hn : ∀ t x, 0 ≤ u t x) (T : ℝ) :
    Backward a T (reverse T u) := by
  let F := power a u
  have hg := hu.power ha hn
  refine ⟨fun _ _ _ => hn _ _,(hu.turn T).regular T,
    fun n => reverse T (smoothen (eta n) u),
    fun n => reverse T (forcing (smoothen (eta n) u) (smoothen (eta n) F)),
    fun n => reverse T (smoothen (eta n) F),d.to_curve hu hg hn T,
    fun n => ((hg.smooth (eta_test n)).turn T).regular T,?_,?_,?_⟩
  · intro n r _ x
    simp only [reverse,forcing,Lap,sub_add_cancel]
  · obtain ⟨B,hB,hb⟩ := hu.bound
    obtain ⟨C,_,hc⟩ := hg.bound
    refine ⟨max B C,hB.trans (le_max_left _ _),fun n r _ x => ?_⟩
    have h₁ := (eta_test n).bound_mollify (hb (T-r)) x
    have h₂ := (eta_test n).bound_mollify (hc (T-r)) x
    rw [eta_one,one_mul] at h₁ h₂
    exact ⟨h₁.trans (le_max_left _ _),h₂.trans (le_max_right _ _)⟩
  · exact fun r _ x => ⟨eta_limit (hu.space (T-r)) x,eta_limit (hg.space (T-r)) x⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {μ : State} {v : Density Ω}

theorem Segment.laplace_continuous (h : Segment N μ X v t) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Data f) (hc : Continuous f) (hs : 0 ≤ s) (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, transform f (X t ω) ∂P) =
      ∫ ω in A, transform (functionV a f (t-s)) (X s ω) ∂P := by
  have hb := (duhamel_function hf ha).to_backward (field_function hf ha hc)
    (zero_lt_one.trans ha.1).le (fun r => (hf.sol ha r).nn) t
  simpa only [reverse,sub_self,functionV_zero] using h.backward_laplace ha hb hs hst le_rfl hA

end StableHeat.SPDE

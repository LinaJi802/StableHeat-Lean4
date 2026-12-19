import checks.SecondMoment

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {a d s t r ξ c C L δ k R x m₀ : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {J i j : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
  {H : Twin N μ η X Y u v} {F : ℝ → ℝ≥0∞}

def deviation (Q : Measure Ω) (ℱ : Filtration ℝ m) (X Y : Path Ω) (ξ t : ℝ) : Ω → ℝ :=
  Q[(fun w => moment2 X Y ξ t w - t) | ℱ t]

namespace PinnedLaw
variable [IsProbabilityMeasure Q] (B : PinnedLaw Q ℱ X Y ξ)
include B


omit [IsProbabilityMeasure Q] in
lemma transport2 (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Q[moment2 X Y ξ t | ℱ s] =ᵐ[Q] fun w => moment2 X Y ξ s w + (t-s) := by
  have hu : s ∈ Icc (0:ℝ) 1 := ⟨hs,hst.trans ht⟩
  have hv : t ∈ Icc (0:ℝ) 1 := ⟨hs.trans hst,ht⟩
  have hx := toReal_condLExp (ℱ s) (B.measurable _ hv _ (sqMark_meas ξ))
    ((B.mean2 hv).trans_ne ENNReal.ofReal_ne_top)
  refine hx.symm.trans ?_
  filter_upwards [B.conditional s t hs hst ht _ (sqMark_meas ξ),B.ordered,B.positive _ hu,
    B.finite2 hu] with w he ho hp hf
  have hh := sub_nonneg.mpr hst
  let _ := excessLaw_prob (ho s hu) hp
  rw [normalized_eq] at hf
  rw [he,normalized_eq]
  simp_rw [heat_sq hh]
  rw [lintegral_add_left (sqMark_meas _),lintegral_const,measure_univ,mul_one,
    ENNReal.toReal_add hf.ne ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hh]
  rw [moment2,normalized_eq]

lemma centered (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Q[(fun w => moment2 X Y ξ t w - t) | ℱ s] =ᵐ[Q] fun w => moment2 X Y ξ s w - s := by
  have hi := (B.moments ⟨hs.trans hst,ht⟩).1
  refine (condExp_sub hi (integrable_const t) (ℱ s)).trans ?_
  rw [condExp_const (ℱ.le _)]
  filter_upwards [B.transport2 hs hst ht] with w hw
  simp only [Pi.sub_apply,hw]
  ring

lemma deviation_eq (ht : t ∈ Icc (0:ℝ) 1) :
    deviation Q ℱ X Y ξ t =ᵐ[Q] fun w => moment2 X Y ξ t w - t :=
  B.centered ht.1 le_rfl ht.2

lemma forecast (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Q[deviation Q ℱ X Y ξ t | ℱ s] =ᵐ[Q] deviation Q ℱ X Y ξ s :=
  (condExp_congr_ae (B.deviation_eq ⟨hs.trans hst,ht⟩)).trans
    ((B.centered hs hst ht).trans (B.deviation_eq ⟨hs,hst.trans ht⟩).symm)

lemma lp (ht : t ∈ Icc (0:ℝ) 1) :
    MemLp (deviation Q ℱ X Y ξ t) 2 Q ∧
    (∫ w, deviation Q ℱ X Y ξ t w ^ 2 ∂Q) ≤ 3*t^2 := by
  obtain ⟨hi,hm,hj,hd⟩ := B.moments ht
  have hl := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr hj
  have he := B.deviation_eq ht
  refine ⟨(memLp_congr_ae he).mpr (hl.sub (memLp_const _)),?_⟩
  rw [integral_congr_ae (show (fun w => deviation Q ℱ X Y ξ t w ^ 2) =ᵐ[Q]
    (fun w => (moment2 X Y ξ t w - t)^2) from he.pow_const 2),second_center hl,hm]
  nlinarith only [hd,sq_nonneg t]

end PinnedLaw

end StableHeat.Growth

#print axioms StableHeat.Growth.PinnedLaw.transport2
#print axioms StableHeat.Growth.PinnedLaw.forecast


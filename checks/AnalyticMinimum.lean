import checks.AnalyticWaves

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}
open Both Geometric
variable {k B H₀ ε ξ δ : ℝ}
open SPDE.Dynkin

lemma separated_affine (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ht : c+d+e = 1) (hx : x ≠ y) :
    0 < ∫ r in (1:ℝ)..2, (wave x c d r-wave y c e r)^2 := by
  refine intervalIntegral.integral_pos (by norm_num)
    (show Continuous (fun r => (wave x c d r-wave y c e r)^2) by unfold wave; fun_prop).continuousOn
    (fun _ _ => sq_nonneg _) ?_
  by_contra! h
  have hf : EqOn (affineExp x c d) (affineExp y c e) (Icc (1:ℝ) 2) := by
    intro r hr
    have hp := zero_le_one.trans hr.1
    have hh : wave x c d r = wave y c e r := by
      have hu := le_antisymm (h r hr) (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hu)
    rw [affineExp,affineExp,← wave_square x hc hd hp,← wave_square y hc he hp,hh]
  rcases hx.lt_or_gt with hx|hx
  · exact no_agreement hx hc hd (by linarith) hf.symm
  exact no_agreement hx hc he ht hf

lemma analytic_minimum (ha : 0 < a) (he : 0 < ε) (hl : ε ≤ 1) :
    ∃ C > 0, ∀ p ∈ region ε, C ≤ action a p := by
  have hm : ((1,0),(1,0,0)) ∈ region ε :=
    region_mem zero_le_one le_rfl (by norm_num) (by simpa using hl)
      zero_le_one le_rfl le_rfl (by norm_num)
  obtain ⟨p,hp,h⟩ := (Both.compact ε).exists_isMinOn ⟨_,hm⟩ (action_cont ha).continuousOn
  refine ⟨action a p,?_,fun _ hq => h hq⟩
  have hn := hp.1.1
  apply separated_affine hn.2.1 hn.2.2.1 hn.2.2.2 hp.2.1.2
  intro hu
  have ht := congrArg (·^a) hu
  rw [root_pow ha hn.1.1,root_pow ha hn.1.2] at ht
  exact (abs_pos.mp (he.trans_le hp.2.2)) (sub_eq_zero.mpr ht)

theorem affine_uniform (ha : 0 < a) (he : 0 < ε) (hl : ε ≤ 1) :
    ∃ C > 0, ∀ t s, 0 ≤ t → 0 ≤ s → t+s=1 → ε ≤ |t-s| →
      ∀ u ≥ 0, ∀ v ≥ 0, C*(1+u+v) ≤ ∫ r in (1:ℝ)..2, contrast a t s 1 u v r := by
  obtain ⟨C,hC,h⟩ := analytic_minimum ha he hl
  refine ⟨C,hC,fun t s ht hs hts hd u hu v hv => ?_⟩
  let w := 1+u+v
  have hw : 0 < w := by unfold w; positivity
  have hm : ((t,s),(1/w,u/w,v/w)) ∈ region ε :=
    region_mem ht hs hts hd (by positivity) (by positivity) (by positivity)
      (by rw [← add_div,← add_div]; exact div_self hw.ne')
  rw [unscale _ _ _ _ _ hw,mul_comm C]
  exact mul_le_mul_of_nonneg_left (h _ hm) hw.le

end Details

end Manuscript

#print axioms Manuscript.Details.separated_affine
#print axioms Manuscript.Details.analytic_minimum
#print axioms Manuscript.Details.affine_uniform


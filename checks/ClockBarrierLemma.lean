import checks.OneSidedGap
import checks.StrictNoiseJumps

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
open SPDE.Dynkin Levy
variable {φ : ℝ → ℝ} {w : ℝ}
open Poisson
variable {A B H V : SPDE.Density Ω} {G : Ω → Lone T}
  {Y : Ω → ℝ} {N : Noise a P ℱ} {I J : ℝ → Ω → ℝ}
variable {D₁ D₂ D₃ : Poisson.Field Ω} {b L : ℝ}
variable {p : StableHeat.Mark} {K : ℝ → Ω → ℝ}
variable [IsProbabilityMeasure P]

variable {E : Set Ω} {g₀ : ℝ → ℝ} {w₀ : Ω} {b₀ : ℝ}

omit [IsProbabilityMeasure P] in
lemma closed_clock {D : Ω → Set ℝ} (hc : ∀ᵐ w ∂P, IsCadlag (fun t => I (max t 0) w))
    (hD : ∀ w, IsClosed (D w)) (hd : ∀ t ∈ Icc (1:ℝ) 2, ∀ᵐ w ∂P, I t w ∈ D w) :
    ∀ᵐ w ∂P, ∀ t ∈ Icc (1:ℝ) 2, I t w ∈ D w := by
  have hq : (Icc (1:ℝ) 2 ∩ Joint.rat).Countable :=
    (countable_range (fun q : ℚ => (q:ℝ))).mono inter_subset_right
  have he : ∀ᵐ w ∂P, ∀ r ∈ Icc (1:ℝ) 2 ∩ Joint.rat, I r w ∈ D w :=
    (ae_ball_iff hq).mpr fun r hr => hd r hr.1
  filter_upwards [hc,hd 2 (by constructor <;> norm_num),he] with w hw h₂ hq' t ht
  rcases ht.2.eq_or_lt with h|h
  · exact h.symm ▸ h₂
  have ht' := zero_le_one.trans ht.1
  have hr : Tendsto (fun r => I (max r 0) w) (Joint.right t) (𝓝 (I t w)) := by
    simpa only [max_eq_left ht'] using
      ((hw.isRightContinuous t).tendsto.mono_left
        (show Joint.right t ≤ 𝓝[>] t from nhdsWithin_mono _ inter_subset_right))
  apply (hD w).mem_of_tendsto hr
  unfold Joint.right
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds h)]
    with r hr' hr₂
  have htr : t ≤ r := (show t < r from hr'.2).le
  rw [max_eq_left (ht'.trans htr)]
  exact hq' _ ⟨⟨ht.1.trans htr,hr₂⟩,hr'.1⟩

lemma unclipped {W : ℝ → ℝ} (hc : IsCadlag (fun r => W (max r 0))) (ht : 0 < t) :
    Across W t (W (max t 0) - Function.leftLim (fun r => W (max r 0)) t) := by
  have he (U : Set ℝ) : (fun r => W (max r 0)) =ᶠ[𝓝[U] t] W := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (le_mem_nhds ht)] with r hr
    rw [max_eq_left (show 0 ≤ r from hr)]
  exact (across_cadlag hc _).congr (he _) (he _)

lemma no_drop (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hμ : μ ≠ 0)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hb : ∀ t ∈ Icc (1:ℝ) 2, ∀ᵐ w ∂P, I 1 w ^ 2 ≤ I t w ^ 2) :
    ∀ᵐ w ∂P, 0 < I 1 w → ∀ t ∈ Icc (1:ℝ) 2, I 1 w ≤ I t w := by
  have hh := closed_clock (D := fun w => {y : ℝ | I 1 w ^ 2 ≤ y ^ 2})
    hi.cadlag (fun _ => isClosed_le continuous_const (continuous_id.pow 2)) hb
  filter_upwards [hi.cadlag,upwards ha hd hμ hi (by norm_num),hh] with w hc hj hw h₁ t ht
  have hp (r) (hr : r ∈ Ioc (1:ℝ) 2) :
      Function.leftLim (fun z => I (max z 0) w) r ≤ I (max r 0) w := by
    have hr' : r ∈ Ioo (0:ℝ) 3 :=
      ⟨zero_lt_one.trans hr.1,hr.2.trans_lt (by norm_num)⟩
    exact sub_nonneg.mp (hj r hr' _ (unclipped (W := fun z => I z w) hc hr'.1)).1
  have he := barrier hc hp (by simpa only [max_eq_left zero_le_one] using h₁)
    (fun r hr => by simpa only [max_eq_left zero_le_one,max_eq_left (zero_le_one.trans hr.1)]
      using (show I 1 w ^ 2 ≤ I r w ^ 2 from hw r hr)) t ht
  simpa only [max_eq_left zero_le_one,max_eq_left (zero_le_one.trans ht.1)] using he

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.closed_clock
#print axioms Manuscript.Mesh.unclipped
#print axioms Manuscript.Mesh.no_drop


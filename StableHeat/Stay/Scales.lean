import StableHeat.Packing
import StableHeat.Stay.Test

/-! Simultaneous spatial concentration on a countable family of shrinking time windows. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

variable {B D R K δ u v : ℝ} {F G : ℝ → World → ℝ}


lemma Couple.stay (H : Couple a d μ ν m) (hp : Pin μ ν m ξ) (hf : Mask f L)
    (hξ : f ξ = 1) (ht : T ∈ Icc (0:ℝ) 1) (hb : L*T ≤ 1/4) :
    Likely (biased a d μ ν m) (4*(L*T)) (Checks (margin a d μ ν f) T) := by
  refine Pays.checks (Y := fun ω => 4*leak a d μ ν f T ω) ?_ H ht.1
  refine ⟨fun _ _ => read_margin _ _ _ _ hf.reg.bb _,
    ((H.leak_bound hf hξ hp ht.1).scale (by norm_num : (0:ℝ) ≤ 4)).bigger
      (le_of_eq (by ring)),?_⟩
  intro t ht' A hA he
  rw [H.event ⟨ht'.1,ht'.2.trans ht.2⟩ hA,div_mul_cancel₀ _ H.pos.ne']
  exact H.loss_cover hf ht'.1 ht'.2 hb hA he

lemma likely_summable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : ℕ → Ω → Prop} {e : ℕ → ℝ} (h : ∀ i, Likely P (e i) (E i)) (he : Summable e) :
    Likely P (∑' i, e i) (fun ω => ∀ i, E i ω) := by
  have hn (i) : 0 ≤ e i := measureReal_nonneg.trans (h i)
  unfold Likely
  simp only [not_forall,ofPred_exists]
  refine (ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hn)) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg hn he]
  refine (measure_iUnion_le _).trans (tsum_le_tsum (fun i => ?_))
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hn i)).mpr (h i)

def dwell (b δ r : ℝ) := b*r^(2+δ)
structure Timing (C δ b : ℝ) : Prop where
  hC : 0 < C
  delta : 0 < δ
  pos : 0 < b
  small : b ≤ 1/8
  error : 2*C*b ≤ 1/4
  sum : ∑' i, 8*C*b*grid i^δ ≤ 1/10

lemma timing (hc : 0 < C) (hd : 0 < δ) : ∃ b, Timing C δ b := by
  let A := ∑' i, grid i^δ
  have ha : 0 ≤ A := tsum_nonneg (fun i => rpow_nonneg (grid_pos i).le _)
  let b := min (1/8) (min (1/(8*C)) (1/(80*C*(1+A))))
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,hc,hd,hb,min_le_left ..,?_,?_⟩
  · have he : b ≤ 1/(8*C) := (min_le_right ..).trans (min_le_left ..)
    rw [le_div_iff₀ (by positivity)] at he
    linarith only [he]
  rw [tsum_mul_left]
  change 8*C*b*A ≤ _
  have he : b ≤ 1/(80*C*(1+A)) := (min_le_right ..).trans (min_le_right ..)
  rw [le_div_iff₀ (by positivity)] at he
  nlinarith only [he,mul_pos hb hc]

def focused (a d : ℝ) (μ ν : State) (ξ b δ : ℝ) (ω : World) :=
  ∀ i, Checks (margin a d μ ν (lens (grid i) ξ)) (2*dwell b δ (grid i)) ω

namespace Timing
variable (hT : Timing C δ b)
include hT
lemma duration (hr : r ∈ Ioc (0:ℝ) 1) : dwell b δ r ∈ Ioc 0 (1/8) :=
  ⟨mul_pos hT.pos (rpow_pos_of_pos hr.1 _),
    (mul_le_of_le_one_right hT.pos.le (rpow_le_one hr.1.le hr.2
      (add_nonneg two_pos.le hT.delta.le))).trans hT.small⟩
lemma window (hr : r ∈ Ioc (0:ℝ) 1) : 2*dwell b δ r ∈ Icc (0:ℝ) 1 :=
  ⟨(mul_pos two_pos (hT.duration hr).1).le,by linarith [(hT.duration hr).2]⟩

omit hT in
lemma scale (hr : 0 < r) (b δ C) :
    C/r^2*(2*dwell b δ r) = 2*C*b*r^δ := by
  rw [dwell,rpow_add hr,rpow_two]
  field_simp

lemma short (hr : r ∈ Ioc (0:ℝ) 1) : C/r^2*(2*dwell b δ r) ≤ 1/4 := by
  rw [scale hr.1]
  exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg two_pos.le hT.hC.le) hT.pos.le)
    (rpow_le_one hr.1.le hr.2 hT.delta.le)).trans hT.error

lemma focus (hl : Lenses C) (H : Couple a d μ ν m) (hp : Pin μ ν m ξ) :
    Likely (biased a d μ ν m) (1/10) (focused a d μ ν ξ b δ) := by
  have := H.prob
  refine Likely.weaken (likely_summable
    (E := fun i => Checks (margin a d μ ν (lens (grid i) ξ)) (2*dwell b δ (grid i)))
    ?_ ((Selection.grid_power hT.delta).mul_left (8*C*b))) hT.sum
  intro i
  refine (H.stay hp (hl _ (grid_pos i) ξ) (lens_one (grid_pos _) _)
    (hT.window (Mix.grid_mem i)) (hT.short (Mix.grid_mem i))).weaken ?_
  rw [scale (grid_pos _)]
  exact le_of_eq (by ring)

end Timing
end StableHeat.Cut


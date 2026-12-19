import StableHeat.Growth

/-! Controlling the cost of increments of the regularized ordered difference by its initial mass. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base toll
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

open Poisson SPDE.Dynkin Function
variable {B D z₀ : ℝ}


lemma Good.ordered_density (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d)
    (ho : (ν : Measure ℝ) ≤ μ) (t x) : density a d ν t ω x ≤ density a d μ t ω x :=
  ENNReal.toReal_mono (h.finite_limit ha hd t x) (comparison ha d ho ω t x)

lemma slice_at (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (ht : 0 < t) :
    ∀ᵐ ω ∂base a, Represents (state a d μ t ω) (density a d μ t ω) :=
  (represents_at ha hd μ ht).mono fun _ h =>
    ⟨(predictable _ _ _).space _ _,density_nn _ _ _ _ _,h⟩

lemma Couple.density_gap (H : Couple a d μ ν m) (ht : 0 < t) :
    Budget ((base a).prod volume) (fun q =>
      |density a d μ t q.1 q.2 - density a d ν t q.1 q.2|) m := by
  have he : Budget (base a) (excess a d μ ν t) m :=
    ⟨H.nn _,H.int ht.le,(H.mean ht.le).le⟩
  have hm := (mdensity a d μ (measurable_const (a := t)) (measurable_fst (β := ℝ)) measurable_snd).sub
    (mdensity a d ν (measurable_const (a := t)) measurable_fst measurable_snd)
  refine Budget.prod (by simpa only [Real.norm_eq_abs] using! hm.norm)
    (ae_of_all _ fun _ => abs_nonneg _) he ?_
  filter_upwards [good H.ha H.hd μ,slice_at H.ha H.hd μ ht,slice_at H.ha H.hd ν ht] with ω hw hu hv
  refine ⟨ae_of_all _ fun _ => abs_nonneg _,(hu.slice.int.sub hv.slice.int).abs,?_⟩
  have he' (x) := abs_of_nonneg (sub_nonneg.mpr
    (hw.ordered_density (zero_lt_one.trans H.ha.1) H.hd.le H.order t x))
  simp_rw [he']
  rw [integral_sub hu.slice.int hv.slice.int]
  have h₁ := hu.eval (fun _ => 1)
  have h₂ := hv.eval (fun _ => 1)
  simp only [eval_one,pair,mul_one] at h₁ h₂
  rw [← h₁,← h₂]
  exact le_rfl

lemma toll_cut (ha : a ∈ Ioo (1:ℝ) 2) (_hd : 0 < d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) :
    Budget (nu a) (fun z => toll |J a d x z*c - J a d y z*c|) (c^a * |x-y|) := by
  have h := Joint.toll_roots ha hx hy (abs_of_nonneg hc).le
  refine h.mono (toll_cont.measurable.comp (by unfold J; fun_prop))
    (ae_of_all _ fun _ => toll_nn _) ?_
  filter_upwards with z
  simp only [toll,abs_abs]
  apply κ_mono (abs_nonneg _)
  rw [← sub_mul,← sub_mul,← mul_sub,mul_comm c,mul_right_comm (root a x - root a y) c z]
  rw [abs_mul,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg c)
  rw [J,J,sub_mul]
  have hle := abs_max_sub_max_le_abs (root a x*z-d) (root a y*z-d) 0
  simpa only [sub_sub_sub_cancel_right] using hle

end StableHeat.Cut


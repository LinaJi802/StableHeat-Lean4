import StableHeat.Stay.Lens

/-! Heat transport for the tested difference and the mean mass outside a spatial test. -/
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


def tested (a d : ℝ) (μ ν : State) (f : ℝ → ℝ) (t : ℝ) (ω : World) :=
  difference (state a d μ t ω) (state a d ν t ω) f
def leak (a d : ℝ) (μ ν : State) (f : ℝ → ℝ) (t : ℝ) (ω : World) :=
  excess a d μ ν t ω - tested a d μ ν f t ω
def margin (a d : ℝ) (μ ν : State) (f : ℝ → ℝ) (t : ℝ) (ω : World) :=
  2*tested a d μ ν f t ω - excess a d μ ν t ω

lemma read_tested (a d μ ν) (hf : BB f) (t) :
    Measurable[flow a t] (tested a d μ ν f t) :=
  ((SPDE.eval_meas hf).comp (adapted ..)).sub ((SPDE.eval_meas hf).comp (adapted ..))
lemma read_margin (a d μ ν) (hf : BB f) (t) :
    Measurable[flow a t] (margin a d μ ν f t) :=
  (measurable_const.mul (read_tested a d μ ν hf t)).sub (excess_meas ..)
lemma int_tested (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ν) (hf : BB f) (ht : 0 ≤ t) :
    Integrable (tested a d μ ν f t) (base a) :=
  (eval_int ha hd μ ht hf).sub (eval_int ha hd ν ht hf)

lemma heat_tested (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ν) (hf : BB f)
    (hs : 0 ≤ s) (ht : s ≤ t) (hA : MeasurableSet[flow a s] A) :
    (∫ ω in A, tested a d μ ν f t ω ∂base a) =
      ∫ ω in A, tested a d μ ν (P (t-s) f) s ω ∂base a := by
  simp only [tested,difference]
  rw [integral_sub (eval_int ha hd μ (hs.trans ht) hf).integrableOn
    (eval_int ha hd ν (hs.trans ht) hf).integrableOn,
    integral_sub (eval_int ha hd μ hs (hf.propagate _)).integrableOn
    (eval_int ha hd ν hs (hf.propagate _)).integrableOn,
    heat_set ha hd μ hs ht hf hA,heat_set ha hd ν hs ht hf hA]

lemma expected_test (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ν) (hf : BB f) (ht : 0 ≤ t) :
    (∫ ω, tested a d μ ν f t ω ∂base a) = difference μ ν (P t f) := by
  simp only [tested,difference]
  rw [integral_sub (eval_int ha hd μ ht hf) (eval_int ha hd ν ht hf),
    heat_mean ha hd μ ht hf,heat_mean ha hd ν ht hf]

namespace Couple
variable (H : Couple a d μ ν m)
include H
lemma leak_bound (hf : Mask f L) (hξ : f ξ = 1) (hp : Pin μ ν m ξ) (ht : 0 ≤ t) :
    Budget (base a) (leak a d μ ν f t) (L*t*m) := by
  have hi := int_tested H.ha H.hd μ ν hf.reg.bb ht
  refine ⟨?_,(H.int ht).sub hi,?_⟩
  · filter_upwards [H.ordered] with ω hw
    exact sub_nonneg.mpr (hf.mass (hw t)).2
  unfold leak
  rw [integral_sub (H.int ht) hi,H.mean ht,expected_test H.ha H.hd μ ν hf.reg.bb ht,
    hp _ ⟨hf.reg.bb.propagate _,P_nonneg hf.nn _⟩]
  have he := (abs_le.mp (hf.movement ht ξ)).1
  rw [hξ] at he
  nlinarith only [mul_le_mul_of_nonneg_right he H.pos.le]

lemma loss_cover (hf : Mask f L) (hs : 0 ≤ s) (ht : s ≤ t) (hb : L*t ≤ 1/4)
    (hA : MeasurableSet[flow a s] A) (h : A ⊆ {ω | margin a d μ ν f s ω < 0}) :
    (∫ ω in A, excess a d μ ν s ω ∂base a) ≤ ∫ ω in A, 4*leak a d μ ν f t ω ∂base a := by
  have hi := int_tested H.ha H.hd μ ν hf.reg.bb (hs.trans ht)
  have hj := int_tested H.ha H.hd μ ν (hf.reg.bb.propagate (t-s)) hs
  have he : (∫ ω in A, tested a d μ ν (P (t-s) f) s ω ∂base a) ≤
      ∫ ω in A, (3/4)*excess a d μ ν s ω ∂base a := by
    refine integral_mono_ae hj.integrableOn ((H.int hs).const_mul _).integrableOn ?_
    filter_upwards [ae_restrict_of_ae H.ordered,ae_restrict_mem ((flow a).le _ _ hA)] with ω hw he
    have hv : 2*tested a d μ ν f s ω - excess a d μ ν s ω < 0 := h he
    have hL := (mul_le_mul_of_nonneg_left (sub_le_self t hs) hf.pos).trans hb
    have hn : 0 ≤ excess a d μ ν s ω := sub_nonneg.mpr (Growth.mass_le (hw s))
    refine (hf.transported (hw s) (sub_nonneg.mpr ht)).trans ?_
    change tested a d μ ν f s ω + L*(t-s)*excess a d μ ν s ω ≤ _
    linarith only [hv,mul_le_mul_of_nonneg_right hL hn]
  rw [integral_const_mul] at he
  unfold leak
  rw [integral_const_mul,integral_sub (H.int (hs.trans ht)).integrableOn hi.integrableOn,
    H.fair hs ht hA,heat_tested H.ha H.hd μ ν hf.reg.bb hs ht hA]
  linarith only [he]

end Couple
end StableHeat.Cut


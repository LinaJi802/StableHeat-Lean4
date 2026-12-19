import StableHeat.Linear.Estimate
import StableHeat.Density.Small

/-! The transported nonlinear difference is a subsolution with point-source killing. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set MeasureTheory Topology Filter Heat Poisson Linear
variable {a s t η L H c d x y : ℝ} {f g : ℝ → ℝ}

def delta (a : ℝ) (f g : ℝ → ℝ) (t x : ℝ) :=
  functionV a g t x - functionV a f t x
def deltaSource (a : ℝ) (f g : ℝ → ℝ) (t x : ℝ) :=
  reaction a (functionV a g) t x - reaction a (functionV a f) t x

lemma delta_traj (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g) :
    Trajectory (delta a f g) (deltaSource a f g) :=
  ((hg.mild ha).trajectory ha (Free.of_function hg.toBB hg.nn)).sub
    ((hf.mild ha).trajectory ha (Free.of_function hf.toBB hf.nn))

lemma delta_nn (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (hle : ∀ z, f z ≤ g z) (t x) : 0 ≤ delta a f g t x :=
  sub_nonneg.mpr (hf.ordered hg ha hle t x)

lemma delta_free (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (hle : ∀ z, f z ≤ g z) (t x) : delta a f g t x ≤ P t (fun z => g z - f z) x := by
  have e := hg.distance hf ha t x
  simp only [abs_of_nonneg (sub_nonneg.mpr (hle _))] at e
  exact (le_abs_self _).trans e

lemma delta_restart (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (hle : ∀ z, f z ≤ g z) (hs : 0 < s) (ht : s ≤ t) (x) :
    delta a f g t x ≤ P (t-s) (delta a f g s) x := by
  rcases ht.eq_or_lt with e|e
  · simp [e]
  have h := delta_free ha (hf.sol ha s) (hg.sol ha s) (hf.ordered hg ha hle s) (t-s) x
  simpa only [delta,function_flow ha hg.toBB hg.nn hs (sub_pos.mpr e),
    function_flow ha hf.toBB hf.nn hs (sub_pos.mpr e),sub_add_cancel] using! h

lemma delta_killing (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (hle : ∀ z, f z ≤ g z) (hL : 0 ≤ L) (hη : 0 < η)
    (hinit : ∀ z, L * heatTest η y z ≤ f z) (ht : 0 < t) (z) :
    deltaSource a f g t z ≤ -(kill a L (t+η) (z-y) * delta a f g t z) := by
  have he := ((heatTest_data hη y).scale hL).ordered hf ha hinit t z
  rw [heatTest_shift ha hL hη] at he
  have hv := (point_vs_heat ha hL hη ht (z-y)).trans he
  have h₁ := slope_convex ha.1 ((hf.sol ha t).nn z) (hf.ordered hg ha hle t z)
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow
      ((point_mild ha hL).nn _ (add_pos ht hη) _) hv (sub_nonneg.mpr ha.1.le))
        (zero_lt_one.trans ha.1).le) (delta_nn ha hf hg hle t z)
  unfold deltaSource reaction kill delta
  rw [neg_sub_neg]
  simpa only [neg_sub,delta] using neg_le_neg (h₂.trans h₁)

theorem delta_estimate (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ M > 0, ∀ s > 0, ∀ η > 0, ∀ H : ℝ, H = s+η → ∀ L : ℝ, 1/2 ≤ L*H^γ a →
    ∀ D ≥ 0, ∀ y : ℝ, ∀ f g, Data f → Data g → (∀ z, f z ≤ g z) →
    (∀ z, L * heatTest η y z ≤ f z) →
    (∀ z, delta a f g s z ≤ H^(-p a)*(D*Linear.E (1/8) ((z-y)/√H))) →
      ∀ t ≥ s, ∀ x, delta a f g t x ≤ M*D*H^(ρ a (Lambda a))*(t+η)^(-(Lambda a+1/2)) := by
  obtain ⟨M,hM,hm⟩ := weak_linear ha (c := 1/2) (d := 1/8) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨M,hM,fun s hs η hη H he L hL D hD y f g hf hg hle hinit hi =>
    hm s hs η hη.le H he L hL D hD y _ _ (delta_traj ha hf hg) ?_ hi⟩
  have hp : 0 < H := he.symm ▸ add_pos hs hη
  have hl := nonneg_of_mul_nonneg_left ((show (0:ℝ) ≤ 1/2 by norm_num).trans hL)
    (rpow_pos_of_pos hp _)
  exact fun _ hr => delta_killing ha hf hg hle hl hη hinit (hs.trans_le hr)

end StableHeat.SPDE

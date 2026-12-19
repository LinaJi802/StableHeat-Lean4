import StableHeat.Scarce.Gaussian

/-! The exponential factor absorbs the possibly large initial Gaussian average. Bounds hold for all measures of bounded total mass. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r h ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}


lemma damp (_hx : 0 ≤ x) (hxy : x ≤ y) :
    exp (-x) - exp (-y) ≤ exp (-x)*(y-x) := by
  have h := mul_le_mul_of_nonneg_left (small_exp (sub_nonneg.mpr hxy)).2 (exp_pos (-x)).le
  rwa [mul_sub,mul_one,← exp_add,show -x + -(y-x) = -y by ring] at h

lemma absorb_one (_hx : 0 ≤ x) : exp (-x)*x ≤ 1 := by
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
  linarith [add_one_le_exp x]

lemma damp_test (μ : State) (hf : Data f) (hg : Data g) (hfg : ∀ x, f x ≤ g x)
    (hb : 0 ≤ b) (hc : 0 ≤ C) (he : ∀ x, g x - f x ≤ C*(1+b*f x)) :
    transform f μ - transform g μ ≤ C*(mass μ+b) := by
  have hn := eval_nn μ hf.nn
  have hi := hf.scale hb
  have hv : eval μ g - eval μ f ≤ C*(mass μ+b*eval μ f) := by
    rw [← eval_scale μ b,← eval_one μ,← eval_add _ (BB.const 1) hi.toBB,← eval_scale]
    unfold eval
    rw [← integral_sub hg.integrable hf.integrable]
    exact integral_mono (hg.integrable.sub hf.integrable)
      (((BB.const 1).integrable.add hi.integrable).const_mul C) he
  refine (damp hn (integral_mono hf.integrable hg.integrable hfg)).trans ?_
  refine (mul_le_mul_of_nonneg_left hv (exp_pos _).le).trans ?_
  rw [mul_left_comm, mul_add (exp _),mul_left_comm (exp _) b]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_left (mass_nn μ) (exp_le_one_iff.mpr (neg_nonpos.mpr hn)))
    (mul_le_of_le_one_right hb (absorb_one hn))) hc

lemma uniform_laplace (ha : a ∈ Ioo (1:ℝ) 2) (hk : k ∈ Ioc (0:ℝ) 1) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ μ, mass μ ≤ B → ∀ ε > 0, ∀ t ≥ ε, ∀ x,
      transform (diracTest a (pulse a ε) t x) μ - transform (infiniteTest a t x) μ ≤
        C*(ε^ρ₀*t^(-ρ₀-k)) := by
  obtain ⟨C,hC,b,hb,hd⟩ := rare_deficit ha hk
  refine ⟨C*(B+b),by positivity,fun μ hm ε he t ht x => ?_⟩
  have h₁ := he.trans_le ht
  have h₂ := pulse_pos a he
  rw [mul_right_comm C]
  exact (damp_test μ (dirac_data ha h₂.le h₁ x) (infinite_data ha h₁ x)
    (fun y => dirac_le_infinite ha h₂.le h₁ y x) hb.le
    (show 0 ≤ C*(ε^ρ₀*t^(-ρ₀-k)) by positivity) (hd ε he t ht x)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) (by positivity))

def flicker (v : ℝ) := exp (-v)-exp (-(2*v))
lemma flicker_ct : Continuous flicker := by unfold flicker; fun_prop
lemma flicker_nn (hx : 0 ≤ x) : 0 ≤ flicker x :=
  sub_nonneg.mpr (exp_le_exp.mpr (by linarith))

lemma flicker_le (hx : 0 ≤ x) : flicker x ≤ 1 :=
  (sub_le_self _ (exp_pos _).le).trans (exp_le_one_iff.mpr (neg_nonpos.mpr hx))

def floorValue (H : Bounds) := exp (-H.c₂)*(1-exp (-H.c₁))
lemma floorValue_pos (H) : 0 < floorValue H :=
  mul_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos H.p₁)))

lemma flicker_lower (h : x ∈ Icc H.c₁ H.c₂) : floorValue H ≤ flicker x := by
  rw [flicker,show -(2*x) = -x + -x by ring,exp_add,← mul_one (exp (-x)),mul_one,
    ← show exp (-x)*(1-exp (-x)) = exp (-x)-exp (-x)*exp (-x) by ring]
  exact mul_le_mul (exp_le_exp.mpr (neg_le_neg h.2))
    (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg h.1)) _)
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr H.p₁.le))) (exp_pos _).le

end StableHeat.Selection

import StableHeat.Transform.Bias

/-! Proposition 3.2. Normalization, entrance and two-scale mixing under the density tilt. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}


def covariance (P : Measure Ω) (F G : Ω → ℝ) :=
  (∫ ω, F ω * G ω ∂P) - (∫ ω, F ω ∂P) * (∫ ω, G ω ∂P)

lemma covariance_symm (P : Measure Ω) (F G : Ω → ℝ) :
    covariance P F G = covariance P G F := by
  unfold covariance; simp only [mul_comm]

namespace Constants
variable (K : Constants a μ R)

def enter := K.e/K.lo
def mixing := 2*K.d*K.hi/K.lo^2

lemma enter_pos : 0 < K.enter := div_pos K.he K.hlo
lemma mixing_pos : 0 < K.mixing := div_pos (mul_pos (mul_pos (by norm_num) K.hd)
  K.hhi) (pow_pos K.hlo _)

lemma enter_bd (H : Spot N μ X u ε t x) (hh : ε ≤ h) (hl : h ≤ 1) (hL : L ≤ 1)
    (J : Local a R L h f) (hc : Continuous f) :
    (∫ ω, 1 - variableZ X t x f ω ∂biased P a ε u t x) ≤ K.enter * L^(a-1) := by
  have hp := H.prob
  have ht := (K.total_bounds H.S H.hd H.ht H.hx H.he).1
  have he := K.small H.S H.hd H.ht.1 H.he hh hl hL J hc
  rw [amount_zero,abs_sub_comm] at he
  rw [integral_sub (integrable_const _) (H.variable_int J.hg),integral_const,probReal_univ,
    one_smul,H.Z_expect,show 1 - amount P a ε u X t x f / total P a ε u t x =
      (total P a ε u t x - amount P a ε u X t x f) / total P a ε u t x by
        rw [sub_div,div_self H.pos.ne'],div_le_iff₀ H.pos]
  refine ((le_abs_self _).trans he).trans ?_
  have hC := K.enter_pos
  have hJ := J.hL
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ K.enter*L^(a-1)))
  have hlo := K.hlo
  unfold enter; exact le_of_eq (by field_simp)

lemma mix_bd (H : Spot N μ X u ε t x) (hh : ε ≤ h) (hl : h ≤ l) (hl' : l ≤ 1)
    (J : Local a R 1 h f) (J' : Local a R 1 l g) (hc : Continuous f) (hc' : Continuous g) :
    |covariance (biased P a ε u t x) (variableZ X t x f) (variableZ X t x g)| ≤
      K.mixing*(h/l)^omega a := by
  have ht := (K.total_bounds H.S H.hd H.ht H.hx H.he).1
  have he := K.determinant H.S H.hd H.ht.1 H.he hh hl hl' J J' hc hc'
  rw [amount_zero] at he
  rw [covariance,H.Z_product J.hg J'.hg,H.Z_expect,H.Z_expect,
    div_mul_div_comm,← mul_div_mul_right _ _ H.pos.ne',← sub_div,abs_div,
    abs_of_pos (mul_pos H.pos H.pos),div_le_iff₀ (mul_pos H.pos H.pos),← sq]
  apply he.trans
  have hl₁ := K.hlo
  have hi := K.mixing_pos
  have hp := J.hh
  have hq := J'.hh
  have hε := H.he.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ht 2) (by positivity : 0 ≤ K.mixing*(h/l)^omega a))
  unfold mixing; exact le_of_eq (by field_simp)

end Constants

def Gaussian (b L : ℝ) (f : ℝ → ℝ) :=
  Continuous f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ L * exp (-b*x^2)

def Observable (a : ℝ) (X : Path Ω) (t x h : ℝ) (f : ℝ → ℝ) :=
  variableZ X t x (test a h f)

/-- The bounds apply at once on a common set of full measure for all
positive scales and all the indicated continuous Gaussian tests. -/
theorem mix (ha : a ∈ Ioo (1:ℝ) 2) (hμ : μ ≠ 0) (hb : 0 < b)
    (S : Solution N μ X u) :
    0 < omega a ∧ ∃ c > 0, ∃ C > 0, ∀ᵐ z ∂spacetime,
      z.1 ∈ Icc (1:ℝ) 2 → |z.2| ≤ 1 → ∀ ε ∈ Ioc (0:ℝ) 1,
      (let Q := biased P a ε u z.1 z.2
       total P a ε u z.1 z.2 ∈ Icc (c * ε^ρ a (Lambda a)) (C * ε^ρ a (Lambda a)) ∧
       IsProbabilityMeasure Q ∧
       (∀ h ∈ Icc ε 1, ∀ L ∈ Ioc (0:ℝ) 1, ∀ f, Gaussian b L f →
         (∫ ω, 1 - Observable a X z.1 z.2 h f ω ∂Q) ≤ C*L^(a-1)) ∧
       (∀ h l, ε ≤ h → h ≤ l → l ≤ 1 → ∀ f g, Gaussian b 1 f → Gaussian b 1 g →
         |covariance Q (Observable a X z.1 z.2 h f) (Observable a X z.1 z.2 l g)| ≤
           C*(h/l)^omega a)) := by
  let R := max 1 (1/b)
  obtain ⟨K⟩ := constants ha hμ (show 1 ≤ R from le_max_left _ _)
  let C := max K.hi (max K.enter K.mixing)
  have hC : 0 < C := lt_max_of_lt_left K.hhi
  have hg {h L f} (hh : 0 < h) (hL : 0 ≤ L) (hf : Gaussian b L f) :
      Local a R L h (test a h f) :=
    local_test hb K.hR (le_max_right _ _) hf.1 hL hf.2 hh
  refine ⟨(omega_bounds ha).1,K.lo,K.hlo,C,hC,?_⟩
  filter_upwards [S.density_point] with z hz ht hx ε hε
  have H := K.spot S hz ht hx hε
  have hn := K.total_bounds S hz ht hx hε
  refine ⟨⟨?_,?_⟩,H.prob,?_,?_⟩
  · rw [mul_comm]; exact hn.1
  · rw [mul_comm]
    exact hn.2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (rpow_nonneg hε.1.le _))
  · intro h hh L hL f hf
    have hc := hf.1
    exact (K.enter_bd H hh.1 hh.2 hL.2 (hg (hε.1.trans_le hh.1) hL.1.le hf)
      (by unfold test; fun_prop)).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (rpow_nonneg hL.1.le _))
  · intro h l hh hl hl' f g hf hG
    have hc := hf.1
    have hc' := hG.1
    have hp := hε.1.trans_le hh
    have hq := hp.trans_le hl
    exact (K.mix_bd H hh hl hl' (hg hp zero_le_one hf) (hg hq zero_le_one hG)
      (by unfold test; fun_prop) (by unfold test; fun_prop)).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))

end StableHeat.Mix

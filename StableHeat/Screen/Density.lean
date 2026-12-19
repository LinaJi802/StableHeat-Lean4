import StableHeat.Screen.Mass
import StableHeat.Density.Small

/-! Control of both tails of the scaled density under the tilt. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}


lemma bump_tail (hc : 0 < c) (hz : 0 ≤ z) (h : z ∉ Icc c (16/c)) :
    bump z ≤ c * exp (-(z/2)) := by
  have he : z ≤ c * exp (z/2) := by
    rcases lt_or_ge z c with hl|hl
    · exact hl.le.trans (le_mul_of_one_le_right hc.le (one_le_exp_iff.mpr (by positivity)))
    · have hp := (div_lt_iff₀ hc).mp (not_le.mp (fun he => h ⟨hl,he⟩))
      have hq : (z/4)^2 ≤ exp (z/2) := by
        rw [show z/2 = z/4+z/4 by ring,exp_add,← sq]
        exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (z/4)]) 2
      linarith only [mul_le_mul_of_nonneg_left hq hc.le,mul_le_mul_of_nonneg_left hp.le hz]
  rw [bump,show -(z/2) = z/2 + -z by ring,exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (exp_pos _).le

lemma pulse_power (ha : a ∈ Ioo (1:ℝ) 2) (hε : 0 < ε) :
    (pulse a ε/2)^(-q a (Lambda a)) = ε^ρ a (Lambda a) / 2^(-q a (Lambda a)) := by
  rw [pulse,div_rpow (by positivity) (by norm_num),← rpow_mul hε.le,
    neg_mul_neg,gamma_q ha]

def band (a ε c d : ℝ) (u : Density Ω) (t x : ℝ) :=
  {ω | pulse a ε * u t ω x ∈ Icc c d}

omit [IsProbabilityMeasure P] in
lemma band_m (S : Solution N μ X u) (ε c d t x) :
    MeasurableSet (band a ε c d u t x) :=
  measurableSet_Icc.preimage ((S.predictable.sample t x).const_mul _)

lemma Spot.tail (G : Spot N μ X u ε t x) (hc : 0 < c) :
    (biased P a ε u t x).real (band a ε c (16/c) u t x)ᶜ * total P a ε u t x ≤
      c * ∫ ω in {ω | 0 < u t ω x}, exp (-(pulse a ε/2*u t ω x)) ∂P := by
  let E := band a ε c (16/c) u t x
  let A := {ω | 0 < u t ω x}
  let F := fun ω => exp (-(pulse a ε/2*u t ω x))
  have hm : MeasurableSet Eᶜ := (band_m G.S ε c (16/c) t x).compl
  have ha : MeasurableSet A := measurableSet_lt measurable_const (G.S.predictable.sample t x)
  have hp := pulse_pos a G.he.1
  have hi : Integrable F P := density_exp_int G.S (by positivity) t x
  rw [G.event hm,div_mul_cancel₀ _ G.pos.ne',← integral_indicator hm,← integral_indicator ha,
    ← integral_const_mul]
  apply integral_mono (G.weight_int.indicator hm) ((hi.indicator ha).const_mul c)
  intro ω
  dsimp only
  by_cases he : ω ∈ Eᶜ
  · rw [indicator_of_mem he]
    rcases (G.S.nonneg t ω x).eq_or_lt with h|h
    · have hh : ω ∉ A := not_lt.mpr h.ge
      rw [indicator_of_notMem hh,weightAt,tilt,bump,← h]; simp
    · rw [indicator_of_mem (show ω ∈ A from h)]
      unfold F
      rw [div_mul_eq_mul_div]
      exact bump_tail hc (mul_pos hp h).le he
  · rw [indicator_of_notMem he]
    exact mul_nonneg hc.le (indicator_nonneg (fun _ _ => (exp_pos _).le) _)

lemma Constants.density_tight (K : Constants a μ R) (S : Solution N μ X u) :
    ∃ c > 0, ∃ d > 0, ∀ {t x ε}, Spot N μ X u ε t x →
      (biased P a ε u t x).real (band a ε c d u t x)ᶜ ≤ 1/8 := by
  obtain ⟨C,hC,h⟩ := S.density_upper K.ha zero_lt_one
  have hl := K.hlo
  let c := 1/8*K.lo*2^(-q a (Lambda a))/C
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,16/c,by positivity,?_⟩
  intro t x ε G
  have he := G.he.1
  have hp := pulse_pos a he
  apply le_of_mul_le_mul_right _ G.pos
  apply (G.tail hc).trans
  apply (mul_le_mul_of_nonneg_left (h _ G.ht.1 _ G.hd _ (div_pos hp (by norm_num : (0:ℝ)<2))) hc.le).trans
  rw [pulse_power K.ha he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (K.total_bounds S G.hd G.ht G.hx G.he).1 (by norm_num : (0:ℝ) ≤ 1/8))
  unfold c
  exact le_of_eq (by field_simp)

end StableHeat.Mix

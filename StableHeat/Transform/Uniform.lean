import StableHeat.Transform.Compare

/-! Bounds for deterministic secants and their limits, with constants uniform in all tests. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}


structure Constants (a : ℝ) (μ : State) (R : ℝ) where
  ha : a ∈ Ioo (1:ℝ) 2
  hμ : μ ≠ 0
  hR : 1 ≤ R
  lo : ℝ
  hi : ℝ
  e : ℝ
  d : ℝ
  hlo : 0 < lo
  hhi : 0 < hi
  he : 0 < e
  hd : 0 < d
  size : ∀ {ε δ t x}, Hit a ε δ → t ∈ Icc (1:ℝ) 2 → |x| ≤ 1 →
    score μ a ε δ t x zero ∈ Icc lo hi
  upper : ∀ {ε δ t x f}, Hit a ε δ → 1 ≤ t → Data f → score μ a ε δ t x f ∈ Icc 0 hi
  entrance : ∀ {ε δ h L t x f}, Hit a ε δ → 1 ≤ t → ε ≤ h → h ≤ 1 → L ≤ 1 →
    Local a R L h f → |score μ a ε δ t x f - score μ a ε δ t x zero| ≤ e*L^(a-1)
  rank : ∀ {ε δ h l f}, Hit a ε δ → ε ≤ h → h ≤ l → l ≤ 1 → Local a R 1 h f →
      ∃ c ∈ Icc (0:ℝ) 1, ∀ T ≥ 1, ∀ x, ∀ g, Local a R 1 l g →
        |score μ a ε δ T x (fun y => g y+f y) - c*score μ a ε δ T x g| ≤ d*(h/l)^omega a

lemma constants (ha : a ∈ Ioo (1:ℝ) 2) (hμ : μ ≠ 0) (hR : 1 ≤ R) :
    Nonempty (Constants a μ R) := by
  obtain ⟨M⟩ := model ha
  obtain ⟨c,hc,h⟩ := M.score_lower hμ
  obtain ⟨d,hd,he⟩ := M.score_rank hμ hR
  refine ⟨ha,hμ,hR,c,M.edge*mass μ,M.testC μ R,d,hc,mul_pos M.edge_pos (mass_pos hμ),
    M.testC_pos hμ hR,hd,fun H ht hx => ⟨h H ht hx,(M.score_bound μ H ht.1 _ data_zero).2⟩,
    fun H ht hf => M.score_bound μ H ht _ hf,?_,he⟩
  intro ε δ l L t x f H ht hh hl hL J
  simpa only [zero,zero_add] using M.score_entrance μ x H data_zero J ht hh hl hL

lemma det {X Y Z W m B : ℝ} (h : |X-c*Y| ≤ m) (h' : |Z-c*W| ≤ m)
    (hY : Y ∈ Icc 0 B) (hW : W ∈ Icc 0 B) : |X*W-Z*Y| ≤ 2*m*B := by
  rw [show X*W-Z*Y = (X-c*Y)*W-(Z-c*W)*Y by ring]
  have hm := (abs_nonneg _).trans h
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hY.1,abs_of_nonneg hW.1,two_mul,add_mul]
  exact add_le_add (mul_le_mul h hW.2 hW.1 hm) (mul_le_mul h' hY.2 hY.1 hm)

namespace Constants
variable (K : Constants a μ R)

lemma cross (H : Hit a ε δ) (hh : ε ≤ h) (hl : h ≤ l) (hl' : l ≤ 1)
    (J : Local a R 1 h f) (J' : Local a R 1 l g) (ht : 1 ≤ t) (x) :
    |score μ a ε δ t x (fun y => g y+f y) * score μ a ε δ t x zero -
     score μ a ε δ t x f * score μ a ε δ t x g| ≤ 2*(K.d*(h/l)^omega a)*K.hi := by
  obtain ⟨c,hc,he⟩ := K.rank H hh hl hl' J
  have he' := he t ht x _ (Local.none a K.hR J'.hh)
  simp only [zero,zero_add] at he'
  exact det (he t ht x g J') he' (K.upper H ht J'.hg) (K.upper H ht data_zero)

lemma normal (S : Solution N μ X u) (hd : DensityPoint P X u t x)
    (ht : t ∈ Icc (1:ℝ) 2) (hx : |x| ≤ 1) (hε : ε ∈ Ioc (0:ℝ) 1) :
    amount P a ε u X t x zero ∈ Icc (ε^ρ a (Lambda a)*K.lo) (ε^ρ a (Lambda a)*K.hi) := by
  have he := score_lim S hd K.ha data_zero continuous_const hε.1
  apply isClosed_Icc.mem_of_tendsto he
  filter_upwards [eventually_hit K.ha hε] with n hn
  have hp := rpow_nonneg hε.1.le (ρ a (Lambda a))
  exact ⟨mul_le_mul_of_nonneg_left (K.size hn ht hx).1 hp,
    mul_le_mul_of_nonneg_left (K.size hn ht hx).2 hp⟩

lemma small (S : Solution N μ X u) (hd : DensityPoint P X u t x)
    (ht : 1 ≤ t) (hε : ε ∈ Ioc (0:ℝ) 1) (hh : ε ≤ h) (hl : h ≤ 1) (hL : L ≤ 1)
    (J : Local a R L h f) (hc : Continuous f) :
    |amount P a ε u X t x f - amount P a ε u X t x zero| ≤ ε^ρ a (Lambda a)*(K.e*L^(a-1)) := by
  apply le_of_tendsto ((score_lim S hd K.ha J.hg hc hε.1).sub
    (score_lim S hd K.ha data_zero continuous_const hε.1)).abs
  filter_upwards [eventually_hit K.ha hε] with n hn
  rw [← mul_sub,abs_mul,abs_of_nonneg (rpow_nonneg hε.1.le _)]
  exact mul_le_mul_of_nonneg_left (K.entrance hn ht hh hl hL J) (rpow_nonneg hε.1.le _)

lemma determinant (S : Solution N μ X u) (hd : DensityPoint P X u t x)
    (ht : 1 ≤ t) (hε : ε ∈ Ioc (0:ℝ) 1) (hh : ε ≤ h) (hl : h ≤ l) (hl' : l ≤ 1)
    (J : Local a R 1 h f) (J' : Local a R 1 l g) (hc : Continuous f) (hc' : Continuous g) :
    |amount P a ε u X t x (fun y => g y + f y) * amount P a ε u X t x zero -
      amount P a ε u X t x f * amount P a ε u X t x g| ≤
        (ε^ρ a (Lambda a))^2 * (2*(K.d*(h/l)^omega a)*K.hi) := by
  have h₁ := (score_lim S hd K.ha (J'.hg.add J.hg) (hc'.add hc) hε.1).mul
    (score_lim S hd K.ha data_zero continuous_const hε.1)
  have h₂ := (score_lim S hd K.ha J.hg hc hε.1).mul (score_lim S hd K.ha J'.hg hc' hε.1)
  apply le_of_tendsto (h₁.sub h₂).abs
  filter_upwards [eventually_hit K.ha hε] with n hn
  let r := ε^ρ a (Lambda a)
  rw [mul_mul_mul_comm r _ r _,mul_mul_mul_comm r _ r _,← mul_sub,abs_mul,
    abs_of_nonneg (mul_self_nonneg r),← sq]
  exact mul_le_mul_of_nonneg_left (K.cross hn hh hl hl' J J' ht x) (sq_nonneg _)

end Constants
end StableHeat.Mix

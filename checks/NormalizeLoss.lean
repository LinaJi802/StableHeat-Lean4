import checks.LossByDips

noncomputable section
namespace StableHeat.Cut.ShortDip
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Growth.SourceStop (Bounded Endpoint)
open Growth.Sampling.Quadratic (Cutoff)
open ProbabilityTheory Function
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

def penalty (a c ε r : ℝ) := (K a*c^(1/a-1))*(r/ε)^(1/a)

lemma balance (ha : 1 < a) : p₀ a*(1/a-1) = -(1/a) := by
  have h := zero_lt_one.trans ha
  field_simp
  linarith [Heat.p_mul ha]

lemma penalty_bound (ha : 1 < a) (he : 0 < ε) (hc : 0 < c) (hr : 0 ≤ r)
    (hm : c*ε^p₀ a ≤ m) : loss a m r ≤ penalty a c ε r := by
  have ht := zero_lt_one.trans ha
  have hx : 1/a-1 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ ht).mpr (by linarith))
  have hh := rpow_le_rpow_of_nonpos (mul_pos hc (rpow_pos_of_pos he _)) hm hx
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (K_pos ha).le (rpow_nonneg hr _))).trans_eq ?_
  rw [mul_rpow hc.le (rpow_nonneg he.le _),← rpow_mul he.le,balance ha,rpow_neg he.le,
    penalty,div_rpow hr he.le]
  ring

lemma penalty_limit (ha : 1 < a) (c ε : ℝ) : Tendsto (penalty a c ε) (𝓝[>] 0) (𝓝 0) := by
  have hp := one_div_pos.mpr (zero_lt_one.trans ha)
  have hc : Continuous (penalty a c ε) :=
    continuous_const.mul ((continuous_id'.div_const ε).rpow_const (fun _ => Or.inr hp.le))
  have he := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simpa only [penalty,zero_div,zero_rpow hp.ne',mul_zero] using he

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.balance
#print axioms StableHeat.Cut.ShortDip.penalty_bound
#print axioms StableHeat.Cut.ShortDip.penalty_limit


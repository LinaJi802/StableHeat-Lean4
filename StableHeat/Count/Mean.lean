import StableHeat.Count.Offer

/-! Compensating all proposals and computing their expected weight. -/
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

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}


lemma valid_integral (a j) {φ : ℝ × ℝ → ℝ≥0∞} (hm : Measurable φ) :
    (∫⁻ p, flag (valid a j p)*φ (p.1,p.2.1) ∂intensity a) =
    nu a (band a j) * ∫⁻ v in slab, φ v ∂spacetime := by
  rw [split_mark _ (f := fun p => flag (valid a j p)*φ (p.1,p.2.1)) ((mflag (mvalid a j measurable_id')).mul
    (hm.comp (measurable_fst.prodMk measurable_snd.fst))),← lintegral_indicator slab_meas,
    ← lintegral_const_mul _ (hm.indicator slab_meas)]
  refine lintegral_congr fun v => ?_
  by_cases hv : v ∈ slab
  · rw [indicator_of_mem hv]
    change (∫⁻ z, flag (valid a j (v.1,v.2,z))*φ v ∂nu a) = _
    have he z : valid a j (v.1,v.2,z) ↔ z ∈ band a j := and_iff_right hv
    simp_rw [fun z => flag_eq (he z)]
    exact (lintegral_mul_const _ (mflag (I := fun z => z ∈ band a j) (mband a j))).trans
      (congrArg (· * φ v) (flag_integral (nu a) (I := fun z => z ∈ band a j) (mband a j)))
  rw [indicator_of_notMem hv]
  simp [valid,hv,flag]

lemma valid_mass (a j) :
    intensity a {p | valid a j p} = nu a (band a j) * ENNReal.ofReal (1/8) := by
  simpa only [mul_one,setLIntegral_one,slab_mass,flag_integral _ (mvalid a j measurable_id')]
    using valid_integral a j (φ := fun _ => 1) measurable_const

namespace Rule
variable (U : Rule)
def offered (a d : ℝ) (μ : State) := counts a (fun ω p => flag (U.offer a d μ ω p))
def taken (a d : ℝ) (μ : State) (B K : ℝ) := counts a (fun ω p => flag (U.take a d μ B K ω p))
def rejected (a d : ℝ) (μ : State) (B K : ℝ) := counts a (fun ω p => flag (U.lost a d μ B K ω p))

lemma offer_mean (a d μ) :
    U.offered a d μ = nu a (band a U.j) * U.total a d μ := by
  rw [offered,counts_eq _ (X := fun ω p => flag (U.offer a d μ ω p)) (mflag (U.moffer a d μ measurable_fst measurable_snd)),total,
    ← valid_integral a U.j (φ := fun v => base a (U.gate a d μ v.1 v.2)) (U.gate_prob a d μ)]
  refine lintegral_congr fun p => ?_
  have he : base a (U.gate a d μ p.1 p.2.1) =
      ∫⁻ ω, flag (ω ∈ U.gate a d μ p.1 p.2.1) ∂base a :=
    (flag_integral _ (I := fun ω => ω ∈ U.gate a d μ p.1 p.2.1)
      (U.mgate a d μ measurable_id' measurable_const measurable_const)).symm
  dsimp only
  rw [he,
    ← lintegral_const_mul' _ _ (flag_fin _)]
  refine lintegral_congr_ae ?_
  filter_upwards [U.score_eq a d μ p.1] with ω he
  rw [flag_eq (U.offer_current ..),offer,flag_and,flag_eq (he p.2.1)]

lemma offer_finite (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (d μ) :
    U.offered a d μ ≠ ∞ := by
  rw [U.offer_mean,band_mass ha hl]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  exact ne_top_of_le_ne_top (by simp [slab_mass] : (∫⁻ _ in slab, 1 ∂spacetime) ≠ ∞)
    (lintegral_mono fun _ => prob_le_one)

lemma offer_lower (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (_hc : 0 ≤ c)
    (h : ENNReal.ofReal (c * rarity a U.j) ≤ U.total a d μ) :
    ENNReal.ofReal (c*rate a) ≤ ENNReal.ofReal (weight a U.j) * U.offered a d μ := by
  rw [U.offer_mean,band_mass ha hl]
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right h _) _)
  rw [← ENNReal.ofReal_mul (intensityBand_pos ha _).le,
    ← ENNReal.ofReal_mul (weight_pos ..).le,← rate_eq ha U.j]
  exact le_of_eq (by congr 1; ring)

lemma split_offers (a d μ B K) :
    U.offered a d μ = U.taken a d μ B K + U.rejected a d μ B K := by
  have hm := mflag (U.mtake a d μ B K measurable_fst measurable_snd)
  rw [offered,taken,rejected,counts,counts,counts,← lintegral_add_left (mN measurable_id' hm)]
  refine lintegral_congr fun ω => ?_
  rw [← lintegral_add_left (mflag (U.mtake a d μ B K measurable_const measurable_id'))]
  refine lintegral_congr fun p => ?_
  rcases le_or_gt (U.load a d μ B ω p) (ENNReal.ofReal K) with h|h
  · rw [take,lost,flag_and,flag_and,yes h,no (not_lt.mpr h),mul_one,mul_zero,add_zero]
  rw [take,lost,flag_and,flag_and,no (not_le.mpr h),yes h,mul_one,mul_zero,zero_add]

end Rule
end StableHeat.Selection


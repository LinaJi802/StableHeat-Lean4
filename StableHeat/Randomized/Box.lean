import StableHeat.Randomized.Size

/-! The entire observation box and all candidates in the full mark band. -/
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

namespace Randomized


def box := Icc (1:ℝ) 2 ×ˢ Icc (-1/4:ℝ) (1/4)

lemma box_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
lemma box_time {v : ℝ × ℝ} (hv : v ∈ box) : v.1 ∈ Icc (1:ℝ) 2 := hv.1
lemma box_space {v : ℝ × ℝ} (hv : v ∈ box) : |v.2| ≤ 1/4 :=
  abs_le.mpr ⟨by linarith [hv.2.1],hv.2.2⟩

lemma slab_sub : slab ⊆ box :=
  fun _ h => ⟨slab_time h,h.2.1.le,h.2.2⟩

lemma box_mass : spacetime box = ENNReal.ofReal (1/2) := by
  rw [spacetime,box,Measure.prod_prod,Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (show Icc (1:ℝ) 2 ⊆ Ioi 0 from fun _ h => zero_lt_one.trans_le h.1),
    Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

def eligible (a : ℝ) (j : ℕ) (p : Mark) := (p.1,p.2.1) ∈ box ∧ p.2.2 ∈ fullBand a j

lemma meligible (a j) (hp : Measurable P) : MeasurableSet {e | eligible a j (P e)} :=
  ((hp.fst.prodMk hp.snd.fst) box_meas).inter (hp.snd.snd (full_meas a j))

lemma eligible_integral (a j) {φ : ℝ × ℝ → ℝ≥0∞} (hm : Measurable φ) :
    (∫⁻ p, flag (eligible a j p)*φ (p.1,p.2.1) ∂intensity a) =
    nu a (fullBand a j) * ∫⁻ v in box, φ v ∂spacetime := by
  rw [split_mark _ (f := fun p => flag (eligible a j p)*φ (p.1,p.2.1)) ((mflag (meligible a j measurable_id')).mul
    (hm.comp (measurable_fst.prodMk measurable_snd.fst))),← lintegral_indicator box_meas,
    ← lintegral_const_mul _ (hm.indicator box_meas)]
  refine lintegral_congr fun v => ?_
  by_cases hv : v ∈ box
  · rw [indicator_of_mem hv]
    change (∫⁻ z, flag (eligible a j (v.1,v.2,z))*φ v ∂nu a) = _
    have he z : eligible a j (v.1,v.2,z) ↔ z ∈ fullBand a j := and_iff_right hv
    simp_rw [fun z => flag_eq (he z)]
    exact (lintegral_mul_const _ (mflag (I := fun z => z ∈ fullBand a j) (full_meas a j))).trans
      (congrArg (· * φ v) (flag_integral (nu a) (I := fun z => z ∈ fullBand a j) (full_meas a j)))
  rw [indicator_of_notMem hv]
  simp [eligible,hv,flag]

lemma eligible_mass (a j) :
    intensity a {p | eligible a j p} = nu a (fullBand a j) * ENNReal.ofReal (1/2) := by
  simpa only [mul_one,setLIntegral_one,box_mass,flag_integral _ (meligible a j measurable_id')]
    using eligible_integral a j (φ := fun _ => 1) measurable_const

end Randomized
end StableHeat.Selection


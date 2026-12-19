import StableHeat.Randomized.Turn

/-! The rank-wise half-period interchange preserves the unconditioned law, also with the independent coins attached. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

namespace Randomized
variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}
variable {u u' : Coins} {g₀ : E → Coins}

lemma mate_integral (ha : a ∈ Ioo (1:ℝ) 2) (j) {F : Mark → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ p, flag (eligible a j p) * F (mate a j p) ∂intensity a) =
      ∫⁻ p, flag (eligible a j p) * F p ∂intensity a := by
  rw [split_mark a (f := fun p => flag (eligible a j p) * F (mate a j p)) ((mflag (meligible a j measurable_id')).mul (hm.comp (mmate a j))),
    split_mark a (f := fun p => flag (eligible a j p) * F p) ((mflag (meligible a j measurable_id')).mul hm)]
  refine lintegral_congr fun v => ?_
  by_cases hv : v ∈ box
  · have he z : eligible a j (v.1,v.2,z) ↔ z ∈ fullBand a j := and_iff_right hv
    simp_rw [fun z => flag_eq (he z)]
    rw [flag_set _ (I := fun z => z ∈ fullBand a j) (full_meas a j),
        flag_set _ (I := fun z => z ∈ fullBand a j) (full_meas a j)]
    exact flip_integral ha j (F := fun z => F (v.1,v.2,z))
      (hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id')))
  simp [eligible,hv,flag]

lemma weighted_pick (ha : a ∈ Ioo (1:ℝ) 2) (j i) {F : World → ℝ≥0∞}
    (hm : Measurable F) :
    (∫⁻ ω in {ω | occurs a j i ω}, F (turn a j i ω) ∂base a) =
      ∫⁻ ω in {ω | occurs a j i ω}, F ω ∂base a := by
  let G := fun p => ∫⁻ ω, flag (index a j ω p = i)*F (mark a ω p) ∂base a
  have hg : Measurable G := by
    refine Measurable.lintegral_prod_right' (ν := base a) (f :=
      fun z : Mark × World => flag (index a j z.2 z.1 = i)*F (mark a z.2 z.1)) ?_
    exact (mflag ((mindex a j measurable_snd measurable_fst)
      (measurableSet_singleton i))).mul (hm.comp (madd _ measurable_snd measurable_fst))
  have he := pick_integral ha j i (X := fun ω p => F (replaceOne a j ω p))
    (hm.comp (mreplaceOne _ _ measurable_fst measurable_snd))
  refine Eq.trans (setLIntegral_congr_fun (moccurs ..) (fun ω h => ?_))
    (he.trans ?_)
  · rw [turn,ite_eq_left (show occurs a j i ω from h)]
  have hk := pick_integral ha j i (X := fun ω _ => F ω) (hm.comp measurable_fst)
  refine Eq.trans ?_ ((mate_integral ha j hg).trans (Eq.trans ?_ hk.symm))
  · refine lintegral_congr fun p => ?_
    dsimp only [G]
    rw [← lintegral_const_mul' _ _ (flag_fin _)]
    refine lintegral_congr_ae ?_
    filter_upwards [wipe_ae a p.1] with ω hw
    rw [atRank,flag_and,replaceOne,wipe_current,hw,mul_assoc]
    rfl
  refine lintegral_congr fun p => ?_
  dsimp only [G]
  rw [← lintegral_const_mul' _ _ (flag_fin _)]
  exact lintegral_congr fun ω => by rw [atRank,flag_and,mul_assoc]

lemma turn_integral (ha : a ∈ Ioo (1:ℝ) 2) (j i) {F : World → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ ω, F (turn a j i ω) ∂base a) = ∫⁻ ω, F ω ∂base a := by
  rw [← lintegral_add_compl _ (moccurs a j i),weighted_pick ha j i hm,
    ← lintegral_add_compl (μ := base a) F (moccurs a j i)]
  refine congrArg (_ + ·) (setLIntegral_congr_fun (moccurs ..).compl fun ω hw => ?_)
  rw [turn,ite_eq_right (show ¬occurs a j i ω from hw)]

theorem turn_preserving (ha : a ∈ Ioo (1:ℝ) 2) (j i) :
    MeasurePreserving (turn a j i) (base a) (base a) := by
  refine ⟨mturn ..,?_⟩
  ext A hA
  rw [Measure.map_apply (mturn ..) hA]
  have he := turn_integral ha j i (mflag (I := fun ω => ω ∈ A) hA)
  exact (flag_integral (base a) (I := fun ω => turn a j i ω ∈ A)
    ((mturn ..) hA)).symm.trans (he.trans (flag_integral _ (I := fun ω => ω ∈ A) hA))

def T (a : ℝ) (j i : ℕ) : Outcome → Outcome := Prod.map (turn a j i) id

theorem T_preserving (ha : a ∈ Ioo (1:ℝ) 2) (j i) :
    MeasurePreserving (T a j i) (sample a) (sample a) :=
  (turn_preserving ha j i).prod (MeasurePreserving.id coins)

end Randomized
end StableHeat.Selection


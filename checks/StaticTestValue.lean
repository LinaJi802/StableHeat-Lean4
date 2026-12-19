import checks.FixedDriftLaw
import checks.RewardSlope

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open Manuscript.Details
variable {b d x : ℝ}

def offset (ε : ℝ) (X Y : Path Ω) (s h x : ℝ) (w : Ω) :=
  (shifted q ε).val (probe X Y s h x w)

def pay (ε : ℝ) (P : Measure Ω) (X Y : Path Ω) (s h x : ℝ) :=
  ∫ w, offset q ε X Y s h x w ∂P

omit m in
lemma offset_eq (ε : ℝ) (X Y : Path Ω) (s h x : ℝ) (w) :
    offset q ε X Y s h x w = q.φ (heat X s h x w-heat Y s h x w)
      (amount X Y s h x w+ε) := by
  simp [offset,shifted_val,probe,amount]

omit m in
lemma offset_bound (X Y : Path Ω) (s : ℝ) (hh : 0 < h) (he : 0 ≤ ε) (x : ℝ) (w) :
    |offset q ε X Y s h x w| ≤ amount X Y s h x w := by
  rw [offset_eq,abs_of_nonneg (q.φ_nn _ _)]
  have hx := heat_nn X s hh x w
  have hy := heat_nn Y s hh x w
  exact (q.φ_le _ (add_nonneg (add_nonneg hx hy) he)).trans (sub_sum hx hy)

variable {S : Type*} [MeasurableSpace S] {r z : S → ℝ}

omit [IsProbabilityMeasure P] in
lemma moffset (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hs : 0 ≤ s)
    (ε : ℝ) (hr : Measurable r) (hz : Measurable z) {w : S → Ω} (hw : Measurable w) :
    Measurable (fun i => offset q ε X Y s (r i) (z i) (w i)) := by
  have hu := mM (((hx.adapted s hs).mono (ℱ.le _) le_rfl).comp hw) hr hz
  have hv := mM (((hy.adapted s hs).mono (ℱ.le _) le_rfl).comp hw) hr hz
  simp only [offset_eq]
  exact q.mφ (hu.sub hv) ((hu.add hv).add_const ε)

lemma mpay (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hs : 0 ≤ s)
    (ε : ℝ) (hr : Measurable r) (hz : Measurable z) :
    Measurable (fun i => pay q ε P X Y s (r i) (z i)) :=
  (moffset q hx hy hs ε (hr.comp measurable_fst) (hz.comp measurable_fst)
    measurable_snd).stronglyMeasurable.integral_prod_right'.measurable

lemma pay_zero (P : Measure Ω) (X Y : Path Ω) (s h x : ℝ) :
    pay q 0 P X Y s h x = reward q P X Y s h x := by
  simp only [pay,reward,offset_eq,add_zero,endpoint]

end StableHeat.Physical

#print axioms StableHeat.Physical.offset_eq
#print axioms StableHeat.Physical.offset_bound
#print axioms StableHeat.Physical.moffset
#print axioms StableHeat.Physical.mpay
#print axioms StableHeat.Physical.pay_zero


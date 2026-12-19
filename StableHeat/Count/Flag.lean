import StableHeat.Band.Jump

/-! Nonnegative indicators and insertion identities for one point and two distinct points. -/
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


open Classical in
def flag (p : Prop) : ℝ≥0∞ := if p then 1 else 0
lemma yes {p} (h : p) : flag p = 1 := by simp [flag,h]
lemma no {p} (h : ¬p) : flag p = 0 := by simp [flag,h]
lemma flag_le (p) : flag p ≤ 1 := by by_cases h : p <;> simp [flag,h]
lemma flag_fin (p) : flag p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (flag_le p)
lemma flag_and (p q) : flag (p ∧ q) = flag p * flag q := by
  by_cases h : p
  · rw [and_iff_right h,yes h,one_mul]
  rw [no (fun hpq => h hpq.1),no h,zero_mul]
lemma flag_eq {p q} (h : p ↔ q) : flag p = flag q := congrArg flag (propext h)
lemma mflag (h : MeasurableSet {e | I e}) : Measurable fun e => flag (I e) := by
  classical
  exact Measurable.ite h measurable_const measurable_const
lemma flag_integral (μ : Measure E) (h : MeasurableSet {e | I e}) :
    (∫⁻ e, flag (I e) ∂μ) = μ {e | I e} := by
  rw [← lintegral_indicator_one h]
  exact lintegral_congr fun e => by by_cases he : I e <;> simp [he,flag]
lemma flag_set (μ : Measure E) (h : MeasurableSet {e | I e}) (f : E → ℝ≥0∞) :
    (∫⁻ e, flag (I e)*f e ∂μ) = ∫⁻ e in {e | I e}, f e ∂μ := by
  rw [← lintegral_indicator h]
  exact lintegral_congr fun e => by by_cases he : I e <;> simp [flag,he]

def counts (a : ℝ) (X : World → Mark → ℝ≥0∞) := ∫⁻ ω, ∫⁻ p, X ω p ∂N ω ∂base a
def pairs (a : ℝ) (Y : World → Mark → Mark → ℝ≥0∞) :=
  ∫⁻ ω, ∫⁻ p, ∫⁻ q, Y ω p q ∂N ω ∂N ω ∂base a
def jointM (Y : World → Mark → Mark → ℝ≥0∞) :=
  Measurable (fun z : (World × Mark) × Mark => Y z.1.1 z.1.2 z.2)
lemma counts_mono {X' : World → Mark → ℝ≥0∞} (a) (h : ∀ ω p, X ω p ≤ X' ω p) :
    counts a X ≤ counts a X' := lintegral_mono fun ω => lintegral_mono (h ω)

lemma counts_eq (a) (hx : Measurable (uncurry X)) :
    counts a X = ∫⁻ p, ∫⁻ ω, X (mark a ω p) p ∂base a ∂intensity a :=
  campbell _ hx

lemma mark_comm (a ω p q) : mark a (mark a ω p) q = mark a (mark a ω q) p := by
  have he ω p i : (mark a ω p i : Measure Mark) = (ω i : Measure Mark) +
      if i = spanningSetsIndex (intensity a) p then Measure.dirac p else 0 := by
    by_cases h : i = spanningSetsIndex (intensity a) p
    · subst i; simp only [mark,add,injectAt,Function.update_self,ite_true]; rfl
    simp [mark,add,injectAt,h]
  funext i
  apply FiniteMeasure.toMeasure_injective
  simp only [he]
  exact add_right_comm _ _ _

lemma pairs_eq (a) (hy : jointM Y) (hz : ∀ ω p, Y ω p p = 0) :
    pairs a Y = ∫⁻ p, ∫⁻ q, ∫⁻ ω, Y (mark a (mark a ω p) q) p q ∂base a
        ∂intensity a ∂intensity a := by
  unfold jointM at hy
  rw [pairs,campbell _ (F := fun ω p => ∫⁻ q, Y ω p q ∂N ω) (mN measurable_fst hy)]
  refine lintegral_congr fun p => ?_
  have hi : Measurable (uncurry (fun ω q => Y (mark a ω p) p q)) :=
    hy.comp (((madd _ measurable_fst measurable_const).prodMk measurable_const).prodMk measurable_snd)
  refine Eq.trans ?_ ((campbell (intensity a) hi).trans ?_)
  · refine lintegral_congr fun ω => ?_
    rw [add_N,lintegral_add_measure,lintegral_dirac,hz,add_zero]
  refine lintegral_congr fun q => lintegral_congr fun ω => ?_
  exact congrArg (fun w => Y w p q) (mark_comm a ω q p)

lemma split_mark (a) {f : Mark → ℝ≥0∞} (hm : Measurable f) :
    (∫⁻ p, f p ∂intensity a) = ∫⁻ r, ∫⁻ z, f (r.1,r.2,z) ∂nu a ∂spacetime := by
  have he := measurePreserving_prodAssoc (volume.restrict (Ioi (0:ℝ))) (volume : Measure ℝ) (nu a)
  exact (he.lintegral_comp hm).symm.trans (lintegral_prod _ (hm.comp he.measurable).aemeasurable)

end StableHeat.Selection


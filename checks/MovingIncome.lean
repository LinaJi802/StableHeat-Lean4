import checks.FixedWeightIdentity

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

variable {S : Type*} [MeasurableSpace S] {r z k : S → ℝ} {b₁ b₂ : S → ℝ → ℝ}

lemma mchargeAt (ε a) (hk : Measurable k) (hz : Measurable z) (hf : Measurable (Function.uncurry b₁))
    (hg : Measurable (Function.uncurry b₂)) {p : S → ℝ × ℝ} (hp : Measurable p) :
    Measurable (fun i => chargeAt q ε a (k i) (z i) (b₁ i) (b₂ i) (p i)) := by
  have hd := (mav hf hz hk).sub (mav hg hz hk)
  have hu := ((mav hf hz hk).add (mav hg hz hk)).add_const ε
  exact q.mrem hd hu (hd.add ((mminus a hk hz hf hg hp.fst).mul hp.snd))
    (hu.add ((mplus a hk hz hf hg hp.fst).mul hp.snd))

lemma mjumpAt (ε a) (hk : Measurable k) (hz : Measurable z)
    (hf : Measurable (Function.uncurry b₁)) (hg : Measurable (Function.uncurry b₂)) :
    Measurable (fun i => jumpAt q ε a (k i) (z i) (b₁ i) (b₂ i)) :=
  (mchargeAt q ε a (hk.comp measurable_fst) (hz.comp measurable_fst) (mlift hf) (mlift hg)
    measurable_snd).stronglyMeasurable.integral_prod_right'.measurable

lemma mIncome_var (hu : Predictable ℱ u) (hv : Predictable ℱ v) (ε T a) (hk : Measurable k)
    (hr : Measurable r) (hz : Measurable z) :
    Measurable (fun i => weightedIncome q ε T P a u v (r i) (k i) (z i)) :=
  (mratio T (hr.add hk) hz).mul
    (mjumpAt q ε a (hk.comp measurable_fst) (hz.comp measurable_fst)
      (Geometric.mdensity hu (hr.comp measurable_fst) measurable_snd)
      (Geometric.mdensity hv (hr.comp measurable_fst)
        measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

lemma mIncome (hu : Predictable ℱ u) (hv : Predictable ℱ v) (ε T a h)
    (hr : Measurable r) (hz : Measurable z) :
    Measurable (fun i => weightedIncome q ε T P a u v (r i) h (z i)) :=
  mIncome_var q hu hv ε T a measurable_const hr hz

lemma income_nn (P : Measure Ω) (a T) (hu : ∀ s ω y, 0 ≤ u s ω y)
    (hv : ∀ s ω y, 0 ≤ v s ω y) (s) (hh : 0 < h) (he : 0 ≤ ε) (x) :
    0 ≤ weightedIncome q ε T P a u v s h x := by
  apply mul_nonneg (ratio_pos _ _ _).le
  apply integral_nonneg
  intro ω
  apply integral_nonneg_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with p hp
  have hn := add_nonneg (A_nn hh (hu s ω) (hv s ω) x) he
  exact q.rem_nn _ _ hn (add_nonneg hn (mul_nonneg
    (mul_nonneg (heat_pos hh _ _).le (add_nonneg (Dynkin.root_nonneg a (hu _ _ _))
      (Dynkin.root_nonneg a (hv _ _ _)))) hp.le))

end StableHeat.Physical

#print axioms StableHeat.Physical.mchargeAt
#print axioms StableHeat.Physical.mjumpAt
#print axioms StableHeat.Physical.mIncome_var
#print axioms StableHeat.Physical.mIncome
#print axioms StableHeat.Physical.income_nn


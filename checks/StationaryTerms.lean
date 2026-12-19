import checks.PayDerivative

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

def chargeAt (ε a h x : ℝ) (f g : ℝ → ℝ) (z : ℝ × ℝ) :=
  q.localRem (D h x f g) (A h x f g+ε) (minus a h x f g z.1) (plus a h x f g z.1) z.2

def jumpAt (ε a h x : ℝ) (f g : ℝ → ℝ) :=
  ∫ z, chargeAt q ε a h x f g z ∂Geometric.spatial a

def income (ε : ℝ) (P : Measure Ω) (a : ℝ) (u v : Density Ω) (s h x : ℝ) :=
  ∫ w, jumpAt q ε a h x (u s w) (v s w) ∂P

def feeAt (ε a h x : ℝ) (u v : Density Ω) (p : Ito.Point Ω) :=
  chargeAt q ε a h x (u p.1.2 p.1.1) (v p.1.2 p.1.1) p.2

omit m in
lemma fixed_charge_eq (u v : Density Ω) (a ε h x p) :
    (shifted q ε).rem (Ito.observe (focus false (heatTest h x)) (focus true (heatTest h x)) u v p.1)
      (Ito.jump a (focus false (heatTest h x)) (focus true (heatTest h x)) u v p) =
      feeAt q ε a h x u v p := by
  rw [shifted_rem]
  change q.rem (signed _) (total _+ε) (signed _+signed _) (total _+ε+total _) = _
  rw [fixed_obs_signed,fixed_obs_total,fixed_jump_signed,fixed_jump_total]
  rfl

lemma income_zero (P : Measure Ω) (a : ℝ) (u v : Density Ω) (s h x : ℝ) :
    income q 0 P a u v s h x = rate q P a u v s h x := by
  simp only [income,rate,jumpAt,chargeAt,Tune.J,Tune.charge,add_zero]

omit [IsProbabilityMeasure P] in
lemma fixed_dir_ae (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : 0 ≤ s) (hh : 0 < h) (t x) (he : 0 ≤ ε) :
    let S := still P a s t (heatTest h x) X Y u v
    (fun w => (shifted q ε).dir (S.state w) (S.drift w)) =ᵐ[clock P s t]
      (fun w => deriv (fun r => offset q ε X Y w.2 r x w.1) h) := by
  dsimp only
  filter_upwards [fixed_state_drift hx hy hs hh t x] with w hw
  rw [hw.1,hw.2,(offset_deriv q X Y _ hh he _ _).deriv]

end StableHeat.Physical

#print axioms StableHeat.Physical.fixed_charge_eq
#print axioms StableHeat.Physical.income_zero
#print axioms StableHeat.Physical.fixed_dir_ae


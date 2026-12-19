import checks.StaticDynkin

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

open Jet (Vec)
variable {Ω : Type*}
lemma fixed_ends (X Y : Path Ω) (h x r ω) :
    Ito.endpoint (focus false (heatTest h x)) (focus true (heatTest h x)) X Y r ω =
      probe X Y r h x ω := by
  funext i
  cases i <;> simp [Ito.endpoint,focus,Ito.zero,eval,
    probe,heat,M]

lemma fixed_obs_total (u v : Density Ω) (h x w) :
    total (Ito.observe (focus false (heatTest h x)) (focus true (heatTest h x)) u v w) =
      A h x (u w.2 w.1) (v w.2 w.1) := by
  simp [total,Ito.observe,Ito.values,focus,Ito.zero,pair,A,av]
lemma fixed_obs_signed (u v : Density Ω) (h x w) :
    signed (Ito.observe (focus false (heatTest h x)) (focus true (heatTest h x)) u v w) =
      D h x (u w.2 w.1) (v w.2 w.1) := by
  simp [signed,Ito.observe,Ito.values,focus,Ito.zero,pair,D,av]
lemma fixed_jump_total (u v : Density Ω) (a h x p) :
    total (Ito.jump a (focus false (heatTest h x)) (focus true (heatTest h x)) u v p) =
      plus a h x (u p.1.2 p.1.1) (v p.1.2 p.1.1) p.2.1 * p.2.2 := by
  simp [total,Ito.jump,Ito.increments,focus,Ito.zero,Dynkin.amp,
    plus,mul_add,add_mul]
lemma fixed_jump_signed (u v : Density Ω) (a h x p) :
    signed (Ito.jump a (focus false (heatTest h x)) (focus true (heatTest h x)) u v p) =
      minus a h x (u p.1.2 p.1.1) (v p.1.2 p.1.1) p.2.1 * p.2.2 := by
  simp [signed,Ito.jump,Ito.increments,focus,Ito.zero,Dynkin.amp,
    minus,mul_sub,sub_mul]


lemma observed_focus (u v : Density Ω) (f : ℝ → ℝ) (w : Ω × ℝ) :
    Ito.observe (focus false f) (focus true f) u v w =
      fun i => if i then pair (v w.2 w.1) f else pair (u w.2 w.1) f := by
  ext i
  cases i <;> simp [Ito.observe,Ito.values,focus,Ito.zero,pair]

end StableHeat.Physical

#print axioms StableHeat.Physical.fixed_ends
#print axioms StableHeat.Physical.fixed_obs_total
#print axioms StableHeat.Physical.fixed_obs_signed
#print axioms StableHeat.Physical.fixed_jump_total
#print axioms StableHeat.Physical.fixed_jump_signed
#print axioms StableHeat.Physical.observed_focus


import checks.WindowSquareAlgebra
import checks.UniformWindowError

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem window_transfer (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (hu : MemLp U 2 P) (hv : MemLp V 2 P)
    (he : Budget P (fun w => (X w-U w)^2 + (Y w-V w)^2) ε)
    (hc : 0 < c) (hl : (2003/2000)*c ≤ ∫ w, max (X w^2) (Y w^2) ∂P)
    (hb : ε ≤ c / 100000000) :
    (1001/1000)*c < ∫ w, max (U w^2) (V w^2) ∂P := by
  have hxy : Integrable (fun w => max (X w^2) (Y w^2)) P :=
    hx.integrable_sq.sup hy.integrable_sq
  have huv : Integrable (fun w => max (U w^2) (V w^2)) P :=
    hu.integrable_sq.sup hv.integrable_sq
  refine pair_transfer_algebra hc hl ?_ (he.le.trans hb)
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    (huv.const_mul (10001 / 10000)) (he.int.const_mul 10001)]
  exact integral_mono hxy ((huv.const_mul _).add (he.int.const_mul _))
    fun w => window_two_squares (X w) (Y w) (U w) (V w)

lemma window_lp (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) {n : ℕ}
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hj : IntegralOn R.toNoise (missing a d (winTest n) (R.field d μ)) T J)
    (ht : t ∈ Icc 0 T) (hT : T ≤ 3) : MemLp (J t) 2 P := by
  have he := uniform_window_error ha hd hi hj ht hT
  have hm : Measurable (J t) := (hj.adapted t ht).mono (ℱ.le _) le_rfl
  have hx := (bare_variance ha hd hi ⟨ht.1,ht.2.trans hT⟩).1
  have hh : MemLp (I t - J t) 2 P :=
    (memLp_two_iff_integrable_sq (hx.aestronglyMeasurable.sub hm.aestronglyMeasurable)).mpr he.int
  simpa only [sub_sub_cancel] using hx.sub hh

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.window_transfer
#print axioms Manuscript.Mesh.window_lp


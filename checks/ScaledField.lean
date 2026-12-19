import checks.BellEvolution

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {h x y z : ℝ} {φ ψ : ℝ → ℝ}


def forward (a h x : ℝ) (φ : ℝ → ℝ) (s : ℝ) := zoom a (h+max s 0) x φ
def forwardOp (a h x : ℝ) (φ : ℝ → ℝ) (s : ℝ) := transported a (h+max s 0) x φ

lemma forward_field (ha : 1 < a) (hh : 0 < h) (x : ℝ) (hc : Continuous φ) (hb : BB φ) :
    SPDE.Field (forward a h x φ) := by
  have hu s : h ≤ h+max s 0 := le_add_of_nonneg_right (le_max_right _ _)
  have hp s := hh.trans_le (hu s)
  have hf : Continuous (Function.uncurry (forward a h x φ)) := by
    unfold Function.uncurry forward zoom coord
    apply Continuous.mul
    · exact (show Continuous (fun q : ℝ × ℝ => h+max q.1 0) by fun_prop).rpow_const
        fun _ => Or.inl ((hp _).ne')
    exact hc.comp ((continuous_snd.sub continuous_const).div
      ((continuous_const.add (continuous_fst.max continuous_const)).sqrt)
      (fun q => (Real.sqrt_pos_of_pos (hp q.1)).ne'))
  obtain ⟨B,hB⟩ := hb.bound
  refine ⟨hf.measurable,fun r => hf.comp (continuous_const.prodMk continuous_id),
    fun y => hf.comp (continuous_id.prodMk continuous_const),h^(-p a)*|B|,by positivity,?_⟩
  intro r y
  have h₀ : 0 < p a := one_div_pos.mpr (sub_pos.mpr ha)
  rw [forward,zoom,abs_mul,abs_of_nonneg (Real.rpow_nonneg (hp r).le _)]
  exact mul_le_mul (rpow_le_rpow_of_nonpos hh (hu r) (neg_nonpos.mpr h₀.le))
    ((hB _).trans (le_abs_self _)) (abs_nonneg _) (by positivity)

lemma op_field (ha : 1 < a) (hh : 0 < h) (x : ℝ)
    (hc : Continuous (Sampling.move a φ)) (hb : BB (Sampling.move a φ)) :
    SPDE.Field (forwardOp a h x φ) := by
  have H := forward_field ha hh x hc hb
  have hu s : h ≤ h+max s 0 := le_add_of_nonneg_right (le_max_right _ _)
  have hp s := hh.trans_le (hu s)
  obtain ⟨B,hB,hb'⟩ := H.bound
  refine ⟨H.meas.div (by fun_prop : Measurable (fun q : ℝ × ℝ => h+max q.1 0)),
    fun r => (H.space r).div_const _,fun y => (H.time y).div (by fun_prop)
      (fun r => (hp r).ne'),B/h,by positivity,?_⟩
  intro r y
  change |forward a h x (Sampling.move a φ) r y / (h+max r 0)| ≤ _
  rw [abs_div,abs_of_pos (hp r)]
  gcongr
  · exact hb' r y
  exact hu r

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.forward_field
#print axioms StableHeat.Growth.Sampling.Quadratic.op_field


import checks.WeightedProduct

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

variable {H : Twin N μ η X Y ξ ξ'} [IsProbabilityMeasure P]
open Laplace


variable {b : ℝ × ℝ} {w₀ : Ω} {R D : ℝ} {p₀ : Mark}

local notation "Eᵇ" => earlyB X Y ξ ξ' a h (Prod.fst b) (Prod.snd b)
local notation "Vᵇ" => cone a ((Prod.fst b)+h) (Prod.snd b)
local notation "Xᵇ" => Laplace.G X Y a 1 h (Prod.fst b) (Prod.snd b)
local notation "Yᵇ" => currentExp Y Vᵇ
local notation "Zᵇ" => signedLog N (halfTime h b) Xᵇ Yᵇ Eᵇ
local notation "Z₀" => secondLog N X Y ξ ξ' h
local notation "Pᵇ" => fiber P X Y μ η a z h (Prod.fst b) (Prod.snd b)
local notation "Sᵇ" => record X Y ξ ξ' a z h Z₀
local notation "Gᵇ" => Laplace.jointLaw P X Y μ η a z h

variable (q : Share H z) (hd : Roof a D) (hy : eval η (window (1/32) 1 0) ≤ R)
  (hm : second μ η z R) (hw : Wide a h)
  (hz : z ≤ exp (-(nSteps h:ℝ)))
include q hd hy hm hw hz

def mixing (μ η : State) (a z h : ℝ) (b : ℝ × ℝ) :=
  ENNReal.ofReal (initial μ η a z h b / normGap μ η a z h)

def fibers (P : Measure Ω) (X Y : Path Ω) (μ η : State) (a z h : ℝ) (b : ℝ × ℝ) :=
  fiber P X Y μ η a z h b.1 b.2

lemma sample_mixture : WeightedLaw Gᵇ sample (mixing μ η a z h) (fibers P X Y μ η a z h) := by
  obtain ⟨h₁,h₂⟩ := Laplace.uniform q hd (tiny_le hz) hy hm hw.step
  unfold Laplace.jointLaw fibers fiber
  apply WeightedLaw.product (w := mixing μ η a z h) (ν := sample) (P := P) (F := fun p => ENNReal.ofReal (Laplace.terminal X Y a z h p / normGap μ η a z h))
    (G := fun b w => ENNReal.ofReal (G X Y a z h b.1 b.2 b.1 w / initial μ η a z h b))
  · exact ((Laplace.terminal_meas H z h).div_const _).ennreal_ofReal
  · filter_upwards [rectangle] with b hb
    exact ((Laplace.int H (time_domain hb).1 le_rfl hb.1.2 hw.step.1 z b.2).aemeasurable.div_const
      _).ennreal_ofReal
  · filter_upwards [rectangle] with b hb
    exact (ENNReal.ofReal_pos.mpr (div_pos (h₂ b hb) h₁)).ne'
  · exact ae_of_all _ fun _ => ENNReal.ofReal_ne_top
  filter_upwards [rectangle] with b hb w
  have ht := h₂ b hb
  rw [mixing,← ENNReal.ofReal_mul (div_nonneg ht.le h₁.le)]
  unfold Laplace.terminal
  congr 1
  field_simp

lemma sample_finite : ∀ᵐ p ∂Gᵇ, account N X Y ξ ξ' h Prod.fst p ≠ ∞ := by
  have hu : Gᵇ ≪ sample.prod P := withDensity_absolutelyContinuous _ _
  have he := (account_meas H h measurable_fst).mono_ac hu
  apply (sample_mixture q hd hy hm hw hz).join
  · exact (he.nullMeasurable (measurableSet_singleton (∞ : ℝ≥0∞))).compl
  filter_upwards [rectangle] with b hb
  have ht := (Laplace.uniform q hd (tiny_le hz) hy hm hw.step).2 b hb
  exact (finite_fiber_correction q (time_domain hb) hw.step.1 ht (halfTime h b)).mono
    fun _ hf => hf.finite

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.sample_mixture
#print axioms StableHeat.Growth.Sampling.Quadratic.sample_finite


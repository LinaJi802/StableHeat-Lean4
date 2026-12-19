import checks.IntegratedGapPower
import checks.RegularMassIntegral
import checks.DifferenceProcess

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open SPDE.Dynkin
open Function ProbabilityTheory
open ShortDip (Room)
variable {η l u v K a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p
open Manuscript.Details (cutRoot cutJump cutRoot_pred cutJump_known regular_mass_integral)
open Counting (Rain)
open Poisson (inputPower peak IntegralOn Known)

variable (R : Rain a P ℱ)
def gapField (d : ℝ) (μ ν : State) : Density Ω :=
  fun t w x => gapRoot a d μ ν t (R.config w) x

def gapPoints (d : ℝ) (μ ν : State) : Poisson.Field Ω :=
  fun w p => cutJump a d (R.field d μ) w p - cutJump a d (R.field d ν) w p

def centeredGap (d : ℝ) (μ ν : State) (t : ℝ) (w : Ω) :=
  (mass (R.path d μ t w) - mass μ) - (mass (R.path d ν t w) - mass ν)

variable [IsProbabilityMeasure P]

lemma gap_predictable (d μ ν) : Predictable ℱ (gapField R d μ ν) := by
  let _ := SPDE.pred ℱ
  have hu := cutRoot_pred a (R.field_pred d μ)
  have hv := cutRoot_pred a (R.field_pred d ν)
  unfold Predictable at hu hv
  exact hu.sub hv

lemma points_known (d μ ν) : Known ℱ (gapPoints R d μ ν) := by
  let _ := Poisson.predict ℱ
  have hu := cutJump_known a d (R.field_pred d μ)
  have hv := cutJump_known a d (R.field_pred d ν)
  unfold Poisson.Known at hu hv
  exact hu.sub hv

variable (H : Couple a d μ ν m)
include H

lemma point_bound (T) : Poisson.Controlled P a T (gapPoints R d μ ν) (gapField R d μ ν) := by
  have he : ∀ᵐ p ∂(volume : Measure ℝ).prod (nu a), 0 < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)
  have hz : ∀ᵐ p ∂intensity a, 0 < p.2.2 := Measure.quasiMeasurePreserving_snd.ae he
  have hg := R.config_law.quasiMeasurePreserving.ae (good H.ha H.hd μ)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hz,
    Measure.quasiMeasurePreserving_fst.ae hg] with q hp hq _
  obtain ⟨hl,hu⟩ := H.jump_bound (p := q.2) hq hp.le
  have hj : gapPoints R d μ ν q.1 q.2 = gapSize a d μ ν (R.config q.1) q.2 :=
    (gapSize_eq (zero_lt_one.trans H.ha.1) H.hd.le ..).symm
  rw [hj,abs_of_nonneg hl,Poisson.linearField,mul_comm]
  exact hu.trans (le_abs_self _)

lemma gap_integral (T) : IntegralOn R.toNoise (gapPoints R d μ ν) T (centeredGap R d μ ν) :=
  Manuscript.Mesh.integral_subtract (regular_mass_integral (R.regular H.ha H.hd μ) T)
    (regular_mass_integral (R.regular H.ha H.hd ν) T) (fun _ _ => rfl)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.gap_predictable
#print axioms StableHeat.Cut.Concentration.points_known
#print axioms StableHeat.Cut.Concentration.point_bound
#print axioms StableHeat.Cut.Concentration.gap_integral


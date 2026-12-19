import checks.JointPathLimits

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

local notation "Xˡ" => beforeG X Y a 1 h (Prod.fst b) (Prod.snd b)
local notation "Yˡ" => fun r w => transform (Vᵇ r) (Paper.prior Y w r)
local notation "Rᵇ" => ratioLog Xᵇ Yᵇ
local notation "Rˡ" => ratioLog Xˡ Yˡ
variable (hw : Wide a h) (hb : b ∈ rect) (hx : IsCadlag (fun r => X (max r 0) w₀))
  (hy : IsCadlag (fun r => Y (max r 0) w₀))
  (hp : ∃ δ > 0, ∀ r ∈ Icc (0:ℝ) b.1, δ ≤ G X Y a 1 h b.1 b.2 r w₀)
include hw hx hy hp
omit m [IsProbabilityMeasure P]


lemma site_jump (hs : p₀.1 ∈ Ioc (0:ℝ) b.1) (hu : Synchronized a X Y ξ ξ' w₀ p₀) :
    0 ≤ Eᵇ (w₀,p₀) ∧ Rᵇ p₀.1 w₀ - Rˡ p₀.1 w₀ = log (1+Eᵇ (w₀,p₀)) := by
  have hh := hw.step.1
  have ha := hw.alpha
  have he : Eᵇ (w₀,p₀) = beforeB X Y ξ ξ' a h b.1 b.2 w₀ p₀ := by
    simp only [earlyB,earlyGap,beforeB,beforeGap,pre_eq hx hs.1,pre_eq hy hs.1]
  have hn : 0 ≤ beforeB X Y ξ ξ' a h b.1 b.2 w₀ p₀ := by
    rcases (hu.nonnegative_gap ha hh hs.2 b.2).eq_or_lt with h|h
    · simp [beforeB,boost,← h]
    exact (hu.toPaired.relative ha hh hs.2 h).1
  have hg := (site_left hw hx hy hp hs).1
  have hf : BB (Vᵇ p₀.1) :=
    (infinite_data ha (show 0 < b.1+h-p₀.1 by linarith [hs.2]) b.2).toBB
  rw [he]
  refine ⟨hn,?_⟩
  have hz := hu.multiplier ha hh hs.2 b.2 1
  rw [changeAt,one_mul] at hz
  unfold ratioLog
  simp only [hz,currentExp,transform]
  rw [hu.old hf,Real.log_exp,Real.log_exp,
    Real.log_mul hg.ne' (by positivity),Real.log_mul (exp_pos _).ne' (by positivity),Real.log_exp]
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.site_jump


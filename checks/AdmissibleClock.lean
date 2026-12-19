import checks.SiteDecrease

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
omit [IsProbabilityMeasure P]


include hb in
theorem site_log_path (hs : SimpleMarks (N.N w₀))
    (ho : ∀ r ∈ Ioc (0:ℝ) 1, (∀ p : Mark, p.1 = r → N.N w₀ {p} = 0) →
      X r w₀ = Paper.prior X w₀ r ∧ Y r w₀ = Paper.prior Y w₀ r)
    (hj : ∀ p : Mark, p.1 ≤ 1 → N.N w₀ {p} ≠ 0 → Synchronized a X Y ξ ξ' w₀ p)
    (hc : FiniteTotal N (corrJump (halfTime h b) Eᵇ) b.1 w₀) (z : ℝ) :
    LikelihoodPath (ell h) (record X Y ξ ξ' a z h Z₀ (b,w₀)).E (Z₀ (b,w₀)) := by
  have ht := time_domain hb
  refine reclock_likelihood (f := fun r => Zᵇ r w₀)
    (g := fun r => previousLog N (halfTime h b) Xᵇ Xˡ Yᵇ Yˡ Eᵇ r w₀)
    hw hb.1 (clock_range hw.step.1 ht.1).2 (fun _ h => signedLog_quiet _ _ _ _ h w₀)
    (path_right hc (fun _ hr => site_right hw hx hy hp hr))
    (path_left hc (fun _ hr => (site_left hw hx hy hp hr).2)) (path_down hc hs ?_ ?_)
  · intro r hr hn
    obtain ⟨ha,hb'⟩ := ho r (Ioc_subset_Ioc_right ht.2 hr) hn
    simp only [ratioLog,G,currentExp,ha,hb',beforeG]
  · intro p ht' hn
    exact site_jump hw hx hy hp ht' (hj p (ht'.2.trans ht.2) hn)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.site_log_path


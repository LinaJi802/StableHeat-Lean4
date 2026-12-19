import checks.SampleMixture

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


omit hw hx hy hp in
lemma log_pair_limit {ι : Type*} {l : Filter ι} {U V : ι → ℝ} {u v : ℝ}
    (hu : Tendsto U l (𝓝 u)) (hv : Tendsto V l (𝓝 v)) (hp : 0 < (v-u)/1) (hq : 0 < v) :
    Tendsto (fun j => log ((V j - U j)/1) - log (V j)) l (𝓝 (log ((v-u)/1)-log v)) :=
  (((hv.sub hu).div_const 1).log hp.ne').sub (hv.log hq.ne')

lemma site_right (hr : r ∈ Icc (0:ℝ) b.1) :
    Tendsto (fun t => Rᵇ t w₀) (𝓝[Icc r b.1] r) (𝓝 (Rᵇ r w₀)) := by
  have hh := hw.step.1
  have ht := cone_transit hw.alpha hh b.1 b.2
  have hl := nhdsWithin_mono r (Icc_subset_Icc_left (b := b.1) hr.1)
  obtain ⟨δ,hd,hδ⟩ := hp
  exact log_pair_limit (ht.vary hr hl (right_state hx hr))
    (ht.vary hr hl (right_state hy hr)) (hd.trans_le (hδ r hr)) (exp_pos _)

lemma site_left (hr : r ∈ Ioc (0:ℝ) b.1) :
    0 < Xˡ r w₀ ∧ Tendsto (fun t => Rᵇ t w₀) (𝓝[<] r) (𝓝 (Rˡ r w₀)) := by
  obtain ⟨δ,hd,hδ⟩ := hp
  have hh := hw.step.1
  have hg := hd.trans_le (left_floor hw.alpha hh hr hx hy hδ)
  have ht := cone_transit hw.alpha hh b.1 b.2
  have hn := Ioc_subset_Icc_self hr
  exact ⟨hg,log_pair_limit (ht.vary hn (past_filter hr) (prior_limit hx hr.1))
    (ht.vary hn (past_filter hr) (prior_limit hy hr.1)) hg (exp_pos _)⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.site_right
#print axioms StableHeat.Growth.Sampling.Quadratic.site_left


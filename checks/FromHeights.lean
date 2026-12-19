import checks.SevenDelta

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
open Growth
variable {b L R m₀ : ℝ} {A : Set Ω} {H : Twin N μ η X Y u v}
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {J i j k : ℕ} {δ C c β ε : ℝ} {w : Ω}
variable [IsProbabilityMeasure P] {Q : Measure Ω} {K D d₀ x y : ℝ}
variable {M G U E : ℕ → ℝ}

local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y

omit m in
lemma find_scale (hd : 0 < δ) (hs : s ∈ Icc 0 (1-grid J))
    (hp : ∃ z > 0, ∀ r ∈ Icc (0:ℝ) 1, z ≤ Mₜ r w)
    (hf : FallBounds X Y b δ J w) :
    ∃ j ≤ J, grid J+s ≤ 2*grid j ∧
        log (Mₜ (epoch J j) w / Mₜ s w) ≤ commonCost b δ + δ*j := by
  rcases epoch_cover hs with rfl|⟨i,hi,he⟩
  · obtain ⟨z,hz,h⟩ := hp
    have ht := hz.trans_le (h 0 ⟨le_rfl,zero_le_one⟩)
    refine ⟨J,le_rfl,by linarith only [grid_pos J],?_⟩
    rw [epoch_last,div_self ht.ne',log_one]
    exact add_nonneg (common_nonneg b hd) (by positivity)
  refine ⟨i+1,hi,?_,(fall_bounds hi hp he).trans ?_⟩
  · have ht := he.2
    unfold epoch at ht
    rw [grid_succ]
    linarith only [ht]
  simpa using hf i hi

def factorAt (β b δ D : ℝ) := (2:ℝ)^(-β)*exp (-(D+commonCost b δ))

omit m in
lemma from_heights (hd : 0 < δ) (hb : 0 < β) (hβ : 7*δ ≤ (β-p a)*log 2)
    (hp : ∃ z > 0, ∀ r ∈ Icc (0:ℝ) 1, z ≤ Mₜ r w)
    (hg : ∀ i ≤ J, -D-6*δ*i ≤ gammaAt a (branchMass X Y J w) i)
    (hf : FallBounds X Y b δ J w) :
    LowerPath Mₜ J β (factorAt β b δ D) w := by
  intro s hs
  obtain ⟨i,hi,he,hf'⟩ := find_scale hd hs hp hf
  obtain ⟨z,hz,h⟩ := hp
  have hx := hz.trans_le (h _ (epoch_mem hi))
  have hy := hz.trans_le (h s ⟨hs.1,hs.2.trans (sub_le_self _ (grid_pos J).le)⟩)
  obtain ⟨h₁,h₂,h₃⟩ := path_chain hx hy hb (hg i hi) hf' hβ hs.1 he
  exact h₃.trans (h₂.trans h₁)

end StableHeat.Restart

#print axioms StableHeat.Restart.find_scale
#print axioms StableHeat.Restart.factorAt
#print axioms StableHeat.Restart.from_heights


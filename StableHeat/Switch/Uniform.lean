import StableHeat.Switch.Marks

/-! Uniform application of the growth and ceiling bounds to the selection rule. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u v : Cut.States} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

variable {S V : Finset Mark}


open Cut (Target States net Ordered evolve walk)
variable {D₀ : Target} {ϖ : World}

def limitSize (a : ℝ) (H : Bounds) := max 1 (major a H)
lemma limitSize_pos (a H) : 0 < limitSize a H := zero_lt_one.trans_le (le_max_left ..)
def Ceiling (a D K : ℝ) := ∀ {d : ℝ} {μ ν : State} {m T : ℝ}, Cut.Couple a d μ ν m → m ≤ D →
    T ∈ Icc (0:ℝ) 1 → Growth.Likely (Cut.biased a d μ ν m) (1/5)
      (Cut.Checks (Cut.ceilingTest a d μ ν K) T)

def Eligible (a d : ℝ) (μ : State) (D₀ : Target) (U : Rule) : Prop :=
  ∀ ω p, U.offer a d μ ω p → wipe p.1 ω = ω →
    ENNReal.ofReal D₀.offer * ENNReal.ofReal (credit a d μ U.j ω p) ≤
      base a (D₀.success a d p.2.1 (age p) (seed a d μ U.j ω p))

lemma Rule.passes (hp : U.offer a d μ ω p) (hw : wipe p.1 ω = ω) :
    U.check a p.2.1 (Cut.state a d μ p.1 ω) (pre a d μ ω p) := by
  have h := hp.2
  rw [Rule.score,hw] at h
  exact h

namespace Selected
variable (hs : Selected a d μ B K U)
include hs
lemma funds (hp : U.offer a d μ ω p) (hw : wipe p.1 ω = ω) :
    0 < credit a d μ U.j ω p ∧ credit a d μ U.j ω p ∈
      Icc (minor a U.H*weight a U.j) (major a U.H*weight a U.j) ∧
      deposit a d μ U.j ω p ≤ major a U.H * weight a U.j := by
  have hv := (Rule.passes hp hw).1.1
  exact ⟨inject_pos hs.ha hs.hl hs.hd (pre_nn ..) hv hp.1.2,
    (injection_bounds hs.ha hs.hl hs.hd (pre_nn ..) hv hp.1.2).2⟩

lemma launch (hp : U.offer a d μ ω p) (hw : wipe p.1 ω = ω) :
    Ordered (seed a d μ U.j ω p) ∧ net (seed a d μ U.j ω p) ≤ major a U.H * weight a U.j := by
  obtain ⟨h,h',_⟩ := hs.funds hp hw
  exact ⟨(seed_couple hs.ha hs.hd.1 h).order,(net_seed ..).trans_le h'.2⟩

end Selected

lemma eligible (U : Rule) (μ B K) (hj : 2 ≤ U.j)
    (hg : Cut.GrowthBound a D₀.β U.η U.L U.H.C₀ (minor a U.H) (limitSize a U.H) D₀.z)
    (hc : Ceiling a (limitSize a U.H) D₀.K) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Selected a d μ B K U → Eligible a d μ D₀ U := by
  filter_upwards [hg U.j U.K U.compact] with d h hs ω p hp hw
  have hv := Rule.passes hp hw
  obtain ⟨h₁,h₂,h₃⟩ := hs.funds hp hw
  have hb : major a U.H ≤ limitSize a U.H := le_max_right ..
  have hm := (h₂.2.trans (mul_le_of_le_one_right (major_pos ..).le (weight_le hs.ha _))).trans hb
  have hx : p.2.1 ∈ Icc (-limitSize a U.H) (limitSize a U.H) :=
    abs_le.mp ((slab_space hp.1.1).trans ((by norm_num : (1:ℝ)/4 ≤ 1).trans (le_max_left ..)))
  have he := h _ hv.2 p.2.1 hx (deposit a d μ U.j ω p)
    ⟨Cut.J_nn ..,h₃.trans (mul_le_mul_of_nonneg_right hb (weight_pos ..).le)⟩
    _ ⟨h₂.1,hm⟩ hv.1.2.2
  have hu := seed_couple hs.ha hs.hd.1 h₁
  have ht := hp.1.shorten hj
  have ht' : age p ∈ Icc (1/2:ℝ) 1 := ⟨hp.1.age.1,hp.1.age.2.trans (by norm_num)⟩
  refine Cut.Target.lower hu ht' (Cut.Target.tilted hu (seed_pin h₁) ht ?_ (hc hu hm ⟨ht.1,ht'.2⟩))
  rw [seed_eq]
  exact he.2

structure Ready (a d : ℝ) (μ : State) (B K c : ℝ) (D₀ : Target) (U : Rule) : Prop
    extends Selected a d μ B K U where
  power : D₀.power < B
  supply : ENNReal.ofReal c ≤ U.supply a d μ B K
  tests : Eligible a d μ D₀ U

end StableHeat.Selection

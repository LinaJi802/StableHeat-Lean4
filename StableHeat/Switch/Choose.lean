import StableHeat.Switch.Uniform

/-! Choosing the scales and constants in the order required by uniformity. -/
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

def Scheme (a : ℝ) (μ : State) (B K c : ℝ) (D₀ : Target) (H : Bounds) : Prop :=
  ∀ᶠ j : ℕ in atTop, ∃ U : Rule, U.H = H ∧ U.j = j ∧
    ∀ᶠ d in 𝓝[>] (0:ℝ), Ready a d μ B K c D₀ U

theorem scheme (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0)
    (hp : p₀ a < 10/9) :
    ∃ B > 1, ∃ K > 0, ∃ c > 0, ∃ D₀ H, Scheme a μ B K c D₀ H := by
  obtain ⟨B,β,δ,hB,hB',hβ,_,hδ,hG⟩ := (packing_iff _ _).mpr hl
  have h₁ : 1 < B := by linarith [one_lt_p ha]
  have hh := Cut.growth ha hp hβ
  obtain ⟨η,hη,hg⟩ := ((show ∀ᶠ k in 𝓝[>] (0:ℝ), 0 < k from self_mem_nhdsWithin).and hh).exists
  obtain ⟨L,hg',K,hK,c,hc,H,hp⟩ := (hg.and (packing ha hl hμ h₁ hB' hη)).exists
  obtain ⟨z,hz,hz'⟩ := hg' _ H.p₀.le _ (minor_pos (zero_lt_one.trans ha.1) H) _
    (limitSize_pos a H).le
  obtain ⟨C,hC,hC'⟩ := Cut.lenses
  obtain ⟨b,hb⟩ := Cut.timing hC hδ
  obtain ⟨R,hR,hR'⟩ := Cut.ceiling_uniform ha.1 (limitSize a H)
  let D₀ : Target := ⟨β,z,R,C,δ,b,(zero_lt_one.trans (one_lt_p ha)).trans hβ,hz,hR,hC',hb⟩
  refine ⟨B,h₁,K,hK,c,hc,D₀,H,?_⟩
  filter_upwards [eventually_ge_atTop 2] with j hj
  obtain ⟨U,hu,hη',hl',hj',hd⟩ := hp j
  have hU : Cut.GrowthBound a D₀.β U.η U.L U.H.C₀ (minor a U.H) (limitSize a U.H) D₀.z := by
    rw [hu,hη',hl']; exact hz'
  have hV : Ceiling a (limitSize a U.H) D₀.K := by rw [hu]; exact hR'
  refine ⟨U,hu,hj',?_⟩
  filter_upwards [hd,eligible U μ B K (hj.trans_eq hj'.symm) hU hV] with d h he
  exact ⟨h.1,hG,h.2.1,he h.1⟩

end StableHeat.Selection

import StableHeat.Compare.Tiny

/-! Every successful switch moves the terminal mass. An inactive mark leaves the coarse approximation unchanged. -/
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

def lastMass (a d : ℝ) (μ : State) (ω : World) := mass (Cut.state a d μ finish ω)
def apart (a d b : ℝ) (μ : State) (r : ℝ) :=
  {ω | r ≤ |lastMass a d μ ω - lastMass a b μ ω|}
lemma mlastMass (a d μ) : Measurable (lastMass a d μ) :=
  Cut.mass_meas.comp (Cut.mstate _ _ _ measurable_const measurable_id')
lemma mapart (a d b μ r) : MeasurableSet (apart a d b μ r) := by
  refine measurableSet_le measurable_const ?_
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((mlastMass a d μ).sub (mlastMass a b μ)).norm

lemma age_add (p : Mark) : p.1+age p = finish := by unfold age; ring

lemma coarse_eq (hp : valid a j p)
    (R : Cut.Continuation a b μ ω p.1 ν ϖ)
    (hn : p ∉ Cut.live a b 2 μ (mark a ω p)) :
    lastMass a b μ (mark a ω p) = lastMass a b μ ω := by
  have he : Cut.bill a b μ ω p = ENNReal.ofReal 0 := by
    rw [ENNReal.ofReal_zero,← Cut.bill_insert a b μ ω p]
    exact nonpos_iff_eq_zero.mp (le_of_not_gt (fun h => hn ⟨⟨hp.pos,hp.time.2.trans (by norm_num)⟩,h⟩))
  have hs := R.insert hp.pos p.2.1 p.2.2 he
  rw [Cut.place_zero] at hs
  have ht := (show (0:ℝ) ≤ 1/2 by norm_num).trans hp.age.1
  rw [lastMass,lastMass,← age_add p,hs.state_eq ht,R.state_eq ht]

lemma move (ha : 0 < a) (hl : Lambda a < 1) (hp : valid a j p) (hw : wins a d μ j D₀ ω p) :
    D₀.floor ≤ |lastMass a d μ (mark a ω p) - lastMass a d μ (mark a ω (swPoint a j p))| := by
  have he := (Cut.Target.record.last hw hp.age.1).1
  rw [net,curve,age_add] at he
  change D₀.floor ≤ lastMass a d μ (mark a ω (hiPoint a j p)) -
    lastMass a d μ (mark a ω (loPoint a j p)) at he
  rcases (hp.sw ha hl).2.2.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [← h₁,← h₂] at he
    exact he.trans (le_abs_self _)
  rw [← h₂,← h₁] at he
  rw [abs_sub_comm]
  exact he.trans (le_abs_self _)

lemma at_least_one (ha : 0 < a) (hl : Lambda a < 1) (hp : valid a j p)
    (R : Cut.Continuation a b μ ω p.1 ν ϖ) (hw : wins a d μ j D₀ ω p)
    (hn : p ∉ Cut.live a b 2 μ (mark a ω p))
    (hn' : swPoint a j p ∉ Cut.live a b 2 μ (mark a ω (swPoint a j p))) :
    mark a ω p ∈ apart a d b μ (D₀.floor/2) ∨
    mark a ω (swPoint a j p) ∈ apart a d b μ (D₀.floor/2) := by
  have he := (move ha hl hp hw).trans (abs_sub_le _ (lastMass a b μ ω) _)
  rw [abs_sub_comm (lastMass a b μ ω)] at he
  simp only [apart,mem_ofPred_eq,coarse_eq hp R hn,coarse_eq (hp.sw ha hl).1 R hn']
  by_contra! h
  linarith only [h.1,h.2,he]

lemma Rule.hit_flip (U : Rule) (ha : 0 < a) (hl : Lambda a < 1) (hp : valid a U.j p)
    (hw : wipe p.1 ω = ω) (h : U.hit a d μ B K D₀ (mark a ω p) p) :
    U.hit a d μ B K D₀ (mark a ω (swPoint a U.j p)) (swPoint a U.j p) := by
  obtain ⟨ht,hv⟩ := (U.hit_insert _ _ _ _ _ _ p hw).mp h
  refine (U.hit_insert _ _ _ _ _ _ (swPoint a U.j p) hw).mpr ⟨⟨⟨(hp.sw ha hl).1,ht.1.2⟩,ht.2⟩,?_⟩
  rw [wins,curve_swap ha hl hp]
  exact hv

end StableHeat.Selection

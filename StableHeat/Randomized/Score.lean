import StableHeat.Randomized.Taper

/-! The compact restriction, pre-jump score and uniform proposal probability. Neither depends on the current size inside the band. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

namespace Randomized
variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}


def widened (U : Rule) : Rule := {U with H := relax U.H}

open Classical in
def grade (U : Rule) (a x : ℝ) (ν : State) (v : ℝ) : ℝ :=
  if ν ∈ U.K then taper U.H U.η U.j (observe a U.L U.j x ν v) else 0

lemma grade_range (U a x ν v) : grade U a x ν v ∈ Icc (0:ℝ) 1 := by
  unfold grade
  split
  · exact taper_range ..
  exact ⟨le_rfl,zero_le_one⟩

lemma grade_one (hp : U.check a x ν v) : grade U a x ν v = 1 := by
  rw [grade,ite_eq_left hp.2,taper_one hp.1]

lemma grade_pos (hp : 0 < grade U a x ν v) : (widened U).check a x ν v := by
  unfold grade at hp
  split at hp
  · exact ⟨taper_pos hp,by assumption⟩
  exact absurd hp (lt_irrefl _)

lemma mgrade (U a) {f g : E → ℝ} {m : E → State}
    (hf : Measurable f) (hm : Measurable m) (hg : Measurable g) :
    Measurable fun e => grade U a (f e) (m e) (g e) := by
  classical
  refine Measurable.ite (hm U.meas) ((taper_cont U.H U.η U.j).measurable.comp ?_) measurable_const
  exact (hg.const_mul _).prodMk ((Cut.mass_meas.comp hm).prodMk
    (Measurable.of_eval fun i => mledger a U.L i hm hf))

def rating (U : Rule) (a d : ℝ) (μ : State) (ω : World) (t x : ℝ) :=
  grade U a x (Cut.state a d μ t (wipe t ω)) (Cut.density a d μ t (wipe t ω) x)

lemma mrating (U a d μ) {f g : E → ℝ} (hw : Measurable w) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun e => rating U a d μ (w e) (f e) (g e)) :=
  mgrade U a hg (Cut.mstate _ _ _ hf (mwipe hf hw)) (Cut.mdensity _ _ _ hf (mwipe hf hw) hg)

lemma rating_range (U a d μ ω t x) : rating U a d μ ω t x ∈ Icc (0:ℝ) 1 := grade_range ..
lemma rating_one (h : U.score a d μ ω t x) : rating U a d μ ω t x = 1 := grade_one h

lemma rating_before (U a d μ ω x) (ht : t ≤ q.1) :
    rating U a d μ (mark a ω q) t x = rating U a d μ ω t x := by
  rcases ht.eq_or_lt with h|h
  · rw [rating,rating,wipe_insert,ite_eq_left h.symm]
  simp only [rating,wipe_insert,ite_eq_right h.ne',Cut.state_before _ _ _ _ _ _ h,
    Cut.density,Cut.limit_before _ _ _ _ _ _ _ h.le]

open Classical in
def chance (U : Rule) (a d : ℝ) (μ : State) (ω : World) (p : Mark) :=
  if eligible a U.j p then proposalRate a U.j * rating U a d μ ω p.1 p.2.1 else 0

lemma mchance (U a d μ) (hw : Measurable w) (hp : Measurable P) :
    Measurable fun e => chance U a d μ (w e) (P e) := by
  classical
  exact Measurable.ite (meligible a U.j hp)
    (measurable_const.mul (mrating U a d μ hw hp.fst hp.snd.fst)) measurable_const

lemma chance_range (U a d μ ω p) : chance U a d μ ω p ∈ Icc (0:ℝ) (proposalRate a U.j) := by
  have h := rating_range U a d μ ω p.1 p.2.1
  unfold chance
  split
  · exact ⟨mul_nonneg (proposalRate_pos ..).le h.1,mul_le_of_le_one_right (proposalRate_pos ..).le h.2⟩
  exact ⟨le_rfl,(proposalRate_pos ..).le⟩

lemma chance_le (hl : Lambda a < 1) (U d μ ω p) : chance U a d μ ω p ≤ 1 :=
  (chance_range ..).2.trans (proposalRate_le hl _)

lemma chance_zero (U d μ ω) (hp : ¬eligible a U.j p) : chance U a d μ ω p = 0 := by
  rw [chance,ite_eq_right hp]

lemma chance_pos (h : 0 < chance U a d μ ω p) :
    eligible a U.j p ∧ (widened U).score a d μ ω p.1 p.2.1 := by
  unfold chance at h
  split at h
  · exact ⟨by assumption,grade_pos ((mul_pos_iff_of_pos_left (proposalRate_pos ..)).mp h)⟩
  exact absurd h (lt_irrefl _)

lemma chance_before (U a d μ ω) (ht : p.1 ≤ q.1) :
    chance U a d μ (mark a ω q) p = chance U a d μ ω p := by
  rw [chance,chance,rating_before _ _ _ _ _ _ ht]

lemma chance_current (U a d μ ω p) :
    chance U a d μ (mark a ω p) p = chance U a d μ ω p :=
  chance_before _ _ _ _ _ le_rfl

lemma chance_past (U a d μ p) : Measurable[flow a p.1] (fun ω => chance U a d μ ω p) :=
  past_map (mchance _ _ _ _ measurable_id' measurable_const) fun _ _ h => chance_before _ _ _ _ _ h.le

end Randomized
end StableHeat.Selection


import StableHeat.Switch.Times

/-! The two alternatives on the same background, and the initial difference. -/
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

def hiPoint (a : ℝ) (j : ℕ) (p : Mark) : Mark := (p.1,p.2.1,high a j p.2.2)
def loPoint (a : ℝ) (j : ℕ) (p : Mark) : Mark := (p.1,p.2.1,low a j p.2.2)
def swPoint (a : ℝ) (j : ℕ) (p : Mark) : Mark := (p.1,p.2.1,flip a j p.2.2)
lemma mhi (a j) : Measurable (hiPoint a j) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk ((mhigh ..).comp measurable_snd.snd))
lemma mlo (a j) : Measurable (loPoint a j) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk ((mlow ..).comp measurable_snd.snd))
lemma msw (a j) : Measurable (swPoint a j) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk ((mflip ..).comp measurable_snd.snd))

lemma valid.sw (hp : valid a j p) (ha : 0 < a) (hl : Lambda a < 1) :
    valid a j (swPoint a j p) ∧ hiPoint a j (swPoint a j p) = hiPoint a j p ∧
    loPoint a j (swPoint a j p) = loPoint a j p ∧
    (p = hiPoint a j p ∧ swPoint a j p = loPoint a j p ∨
      p = loPoint a j p ∧ swPoint a j p = hiPoint a j p) := by
  obtain ⟨h₁,_,h₂,h₃,h₄⟩ := flip_pair ha hl hp.2
  have he (z w : ℝ) (h : z = w) : ((p.1,p.2.1,z) : Mark) = (p.1,p.2.1,w) := by rw [h]
  refine ⟨⟨hp.1,h₁⟩,he _ _ h₂,he _ _ h₃,?_⟩
  exact h₄.imp (fun h => ⟨he _ _ h.1,he _ _ h.2⟩) (fun h => ⟨he _ _ h.1,he _ _ h.2⟩)
lemma valid.size (hp : valid a j p) (ha : 0 < a) (hl : Lambda a < 1) :
    0 < low a j p.2.2 ∧ low a j p.2.2 ≤ high a j p.2.2 ∧ high a j p.2.2 ≤ 2*radius a j := by
  obtain ⟨h₁,h₂,h₃⟩ := sizes ha hl hp.2
  exact ⟨(radius_pos ..).trans_le h₁,
    sub_nonneg.mp ((mul_pos (gap_pos ha) (radius_pos ..)).le.trans h₃),h₂⟩

def seed (a d : ℝ) (μ : State) (j : ℕ) (ω : World) (p : Mark) : States :=
  (post a d μ ω (hiPoint a j p),post a d μ ω (loPoint a j p))
def credit (a d : ℝ) (μ : State) (j : ℕ) (ω : World) (p : Mark) :=
  injection a d j (pre a d μ ω p) p.2.2
def deposit (a d : ℝ) (μ : State) (j : ℕ) (ω : World) (p : Mark) :=
  Cut.J a d (pre a d μ ω p) (low a j p.2.2)

lemma mcredit (a d μ j) (hw : Measurable w) (hp : Measurable P) :
    Measurable fun e => credit a d μ j (w e) (P e) := by
  have := mpre a d μ hw hp
  have h := (mhigh a j).comp hp.snd.snd
  have l := (mlow a j).comp hp.snd.snd
  unfold credit injection Cut.J Dynkin.root
  have h' : Measurable fun e => high a j (P e).2.2 := h
  have l' : Measurable fun e => low a j (P e).2.2 := l
  fun_prop

lemma mseeds (a d μ j) (hw : Measurable w) (hp : Measurable P) :
    Measurable fun e => seed a d μ j (w e) (P e) :=
  (mpost a d μ hw ((mhi _ _).comp hp)).prodMk (mpost a d μ hw ((mlo _ _).comp hp))
lemma seed_past (a d μ j p) : Measurable[flow a p.1] fun ω => seed a d μ j ω p :=
  (post_past a d μ (hiPoint a j p)).prodMk (post_past a d μ (loPoint a j p))
lemma net_seed (a d μ j ω p) : net (seed a d μ j ω p) = credit a d μ j ω p := by
  simp only [net,seed,hiPoint,loPoint,post,Cut.place_mass _ _ (Cut.J_nn ..),pre,credit,injection]
  ring
lemma seed_eq (a d μ j ω p) : seed a d μ j ω p =
    (Cut.place (Cut.state a d μ p.1 ω) p.2.1 (deposit a d μ j ω p + credit a d μ j ω p),
      Cut.place (Cut.state a d μ p.1 ω) p.2.1 (deposit a d μ j ω p)) := by
  rw [deposit,credit,injection,add_sub_cancel]
  rfl
lemma seed_pin (he : 0 < credit a d μ j ω p) :
    Growth.Pin (seed a d μ j ω p).1 (seed a d μ j ω p).2 (credit a d μ j ω p) p.2.1 := by
  rw [seed_eq,deposit,← Cut.place_twice _ _ (Cut.J_nn ..) he.le]
  exact Cut.pin_place _ _ he.le
lemma seed_couple (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (he : 0 < credit a d μ j ω p) :
    Cut.Couple a d (seed a d μ j ω p).1 (seed a d μ j ω p).2 (credit a d μ j ω p) := by
  rw [seed_eq,deposit,← Cut.place_twice _ _ (Cut.J_nn ..) he.le]
  exact Cut.couple_place ha hd _ _ he

end StableHeat.Selection

import StableHeat.Randomized.Box

/-! Explicit continuous score depending on the scaled density, total mass and all prefix observations up to J. -/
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


def least : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => min (least n f) (f (n+1))

lemma least_cont (n) : Continuous (least n) := by
  induction n with
  | zero => exact continuous_apply _
  | succ n ih => exact ih.min (continuous_apply _)

lemma least_le {f : ℕ → ℝ} (hi : i ≤ n) : least n f ≤ f i := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero hi]; exact le_rfl
  | succ n ih =>
    rw [least]
    rcases Nat.eq_or_lt_of_le hi with he | ht
    · rw [he]; exact min_le_right .. 
    exact (min_le_left ..).trans (ih (Nat.le_of_lt_succ ht))

lemma le_least {f : ℕ → ℝ} (hi : ∀ i ≤ n, b ≤ f i) : b ≤ least n f := by
  induction n with
  | zero => exact hi 0 le_rfl
  | succ n ih =>
    rw [least]
    exact le_min (ih fun i h => hi i (Nat.le_succ_of_le h)) (hi _ le_rfl)

abbrev Observations := ℝ × ℝ × (ℕ → ℝ)

def raw (H : Bounds) (η : ℝ) (j : ℕ) (z : Observations) :=
  min (min ((z.1-H.c₁/2)/(H.c₁/2)) ((2*H.c₂-z.1)/H.c₂))
    (min ((2*H.c₃-z.2.1)/H.c₃) (least j fun i => η*i+H.C₀+1-z.2.2 i))

def taper (H : Bounds) (η : ℝ) (j : ℕ) (z : Observations) := max 0 (min 1 (raw H η j z))

lemma taper_cont (H η j) : Continuous (taper H η j) := by
  have hc : Continuous fun z : Observations => least j (fun i => η*(i:ℝ)+H.C₀+1-z.2.2 i) :=
    (least_cont j).comp (continuous_pi fun i => continuous_const.sub
      ((continuous_apply i).comp continuous_snd.snd))
  unfold taper raw
  exact continuous_const.max (continuous_const.min
    ((((continuous_fst.sub continuous_const).div_const _).min
      ((continuous_const.sub continuous_fst).div_const _)).min
       (((continuous_const.sub continuous_snd.fst).div_const _).min hc)))

lemma taper_range (H η j z) : taper H η j z ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

def observe (a L : ℝ) (j : ℕ) (x : ℝ) (ν : State) (v : ℝ) : Observations :=
  (pulse a (grid j)*v,mass ν,fun i => ledger a L x i ν)

lemma taper_one (hp : Pass H a L η j x ν v) :
    taper H η j (observe a L j x ν v) = 1 := by
  have he : 1 ≤ raw H η j (observe a L j x ν v) := by
    refine le_min (le_min ((le_div_iff₀ (show 0 < H.c₁/2 from div_pos H.p₁ two_pos)).mpr ?_)
      ((le_div_iff₀ H.p₂).mpr ?_)) (le_min ((le_div_iff₀ H.p₃).mpr ?_) (le_least ?_))
    · dsimp [observe]; linarith only [hp.1.1]
    · dsimp [observe]; linarith only [hp.1.2]
    · dsimp [observe]; linarith only [hp.2.1]
    intro i hi
    dsimp [observe]
    linarith only [hp.2.2 i hi]
  rw [taper,min_eq_left he,max_eq_right zero_le_one]

lemma taper_pos (hp : 0 < taper H η j (observe a L j x ν v)) :
    Pass (relax H) a L η j x ν v := by
  have hv := (lt_min_iff.mp ((lt_max_iff.mp hp).resolve_left (lt_irrefl _))).2
  simp only [raw,observe,lt_min_iff] at hv
  refine ⟨⟨(sub_pos.mp ((div_pos_iff_of_pos_right (show 0 < H.c₁/2 from div_pos H.p₁ two_pos)).mp hv.1.1)).le,
    (sub_pos.mp ((div_pos_iff_of_pos_right H.p₂).mp hv.1.2)).le⟩,
    (sub_pos.mp ((div_pos_iff_of_pos_right H.p₃).mp hv.2.1)).le,fun i hi => ?_⟩
  change ledger a L x i ν ≤ η*i+(H.C₀+1)
  have hh := hv.2.2.trans_le (least_le hi)
  linarith only [hh]

lemma pass_relax (hp : Pass H a L η j x ν v) : Pass (relax H) a L η j x ν v :=
  taper_pos (by rw [taper_one hp]; exact one_pos)

end Randomized
end StableHeat.Selection


import StableHeat.Compare.Move

/-! Exchanging the mark inside the one-point insertion integral. -/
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

variable {Y₀ : World → Mark → ℝ≥0∞}

lemma exchange (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1)
    (hx : Measurable (uncurry X)) (hy : Measurable (uncurry Y₀))
    (hn : ∀ ω p, ¬ valid a j p → X ω p = 0)
    (he : ∀ p, valid a j p → ∀ᵐ ω ∂base a,
      X (mark a ω p) p ≤ Y₀ (mark a ω p) p + Y₀ (mark a ω (swPoint a j p)) (swPoint a j p)) :
    counts a X ≤ counts a Y₀ + counts a Y₀ := by
  let F := fun p => ∫⁻ ω, Y₀ (mark a ω p) p ∂base a
  have hf : Measurable F := (hy.comp ((madd _ measurable_snd measurable_fst).prodMk
    measurable_fst)).lintegral_prod_right'
  have hm (p) : Measurable fun ω => Y₀ (mark a ω p) p :=
    hy.comp ((madd _ measurable_id' measurable_const).prodMk measurable_const)
  have hi : (∫⁻ p, flag (valid a j p)*F p ∂intensity a) ≤ counts a Y₀ := by
    rw [counts_eq _ hy]
    exact lintegral_mono fun p => mul_le_of_le_one_left zero_le (flag_le _)
  refine le_trans ?_ (add_le_add hi hi)
  have hr := sw_integral ha hl j hf
  calc
    _ ≤ (∫⁻ p, flag (valid a j p)*F p + flag (valid a j p)*F (swPoint a j p) ∂intensity a) := by
      rw [counts_eq _ hx]
      refine lintegral_mono fun p => ?_
      by_cases hv : valid a j p
      · rw [yes hv,one_mul,one_mul]
        exact (lintegral_mono_ae (he p hv)).trans_eq (lintegral_add_left (hm p) _)
      simp only [hn _ p hv,lintegral_zero,zero_le]
    _ = _ := by
      rw [lintegral_add_left (f := fun p => flag (valid a j p)*F p)
        ((mflag (mvalid a j measurable_id')).mul hf),hr]

def priceOfHit (a d b : ℝ) (μ : State) (B K : ℝ) (D₀ : Target) (U : Rule)
    (ω : World) (p : Mark) :=
  active a b μ U.j ω p + flag (ω ∈ apart a d b μ (D₀.floor/2))*flag (U.hit a d μ B K D₀ ω p)

lemma mpriceOfHit (a d b μ B K D₀ U) :
    Measurable (uncurry (priceOfHit a d b μ B K D₀ U)) :=
  (mactive ..).add ((mflag (measurable_fst (mapart ..))).mul
    (mflag (U.mhit _ _ _ _ _ _ measurable_fst measurable_snd)))

lemma pays_hit (h : U.hit a d μ B K D₀ ω p)
    (he : p ∈ Cut.live a b 2 μ ω ∨ ω ∈ apart a d b μ (D₀.floor/2)) :
    1 ≤ priceOfHit a d b μ B K D₀ U ω p := by
  unfold priceOfHit active
  rcases he with he|he
  · rw [yes ⟨h.1.1.1,he⟩]
    exact le_add_right le_rfl
  rw [yes he,yes h,one_mul]
  exact le_add_left le_rfl

lemma moving_cost (hs : Selected a d μ B K U) (hb : 0 < b) (D₀ : Target) :
    (∫⁻ ω, victories a d μ B K D₀ U ω ∂base a) ≤ counts a (priceOfHit a d b μ B K D₀ U) +
      counts a (priceOfHit a d b μ B K D₀ U) := by
  refine exchange (j := U.j) (X := fun ω p => flag (U.hit a d μ B K D₀ ω p))
    hs.ha hs.hl (mflag (U.mhit _ _ _ _ _ _ measurable_fst measurable_snd))
    (mpriceOfHit ..) (fun _ _ h => no (fun e => h e.1.1.1)) ?_
  intro p hp
  filter_upwards [wipe_ae a p.1,Cut.restart hs.ha hb μ hp.pos.le] with ω hw R
  by_cases h : U.hit a d μ B K D₀ (mark a ω p) p
  · rw [yes h]
    have ha := zero_lt_one.trans hs.ha.1
    have h' := U.hit_flip ha hs.hl hp hw h
    by_cases hn : p ∈ Cut.live a b 2 μ (mark a ω p)
    · exact le_add_right (pays_hit h (.inl hn))
    by_cases hn' : swPoint a U.j p ∈ Cut.live a b 2 μ (mark a ω (swPoint a U.j p))
    · exact le_add_left (pays_hit h' (.inl hn'))
    rcases at_least_one ha hs.hl hp R ((U.hit_insert _ _ _ _ _ _ p hw).mp h).2 hn hn' with e|e
    · exact le_add_right (pays_hit h (.inr e))
    exact le_add_left (pays_hit h' (.inr e))
  rw [no h]
  exact zero_le

end StableHeat.Selection

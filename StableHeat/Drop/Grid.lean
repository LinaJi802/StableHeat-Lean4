import StableHeat.Drop.Right

/-! Summable within-step loss and interpolation from the dyadic epochs. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}

open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {J i j l₀ : ℕ} {D₀ : ℝ → Ω → ℝ} {Z : ℕ → Ω → ℝ}


variable {Q : Measure Ω} [IsProbabilityMeasure Q] {β : ℝ}

def discountStep (k : ℝ) := (1-(1/2:ℝ)^k)/50
lemma discountStep_pos (hk : 0 < k) : 0 < discountStep k :=
  div_pos (sub_pos.mpr (rpow_lt_one (by norm_num) (by norm_num) hk)) (by norm_num)

lemma grid_succ_pow (k : ℝ) (i) : grid (i+1)^k = grid i^k * (1/2:ℝ)^k := by
  rw [grid,grid,pow_succ,mul_rpow (by positivity) (by norm_num)]

lemma drop_sum (J : ℕ) (k) :
    ∑ i ∈ Finset.range J, discountStep k * grid i^k ≤ 1/50 := by
  have h i : discountStep k * grid i^k = grid i^k/50 - grid (i+1)^k/50 := by
    rw [discountStep,grid_succ_pow]
    ring
  simp only [h]
  rw [Finset.sum_range_sub' (fun i => grid i^k/50),grid_zero,one_rpow]
  exact sub_le_self _ (div_nonneg (rpow_pos_of_pos (grid_pos J) _).le (by norm_num))

def Drops (D₀ : ℝ → Ω → ℝ) (J : ℕ) (k : ℝ) (ω : Ω) :=
  ∀ i < J, ∀ r ∈ Icc (epoch J (i+1)) (epoch J i),
    discountStep k * grid i^k * D₀ (epoch J (i+1)) ω ≤ D₀ r ω

omit [IsProbabilityMeasure P] in
lemma Backed.drops (W₀ : Backed P ℱ Q D₀ m₀) (J) (hk : 0 < k) :
    Likely Q (1/50) (Drops D₀ J k) := by
  let E i := {ω | ¬∀ r ∈ Icc (epoch J (i+1)) (epoch J i),
    discountStep k * grid i^k * D₀ (epoch J (i+1)) ω ≤ D₀ r ω}
  have hi i (hi : i ∈ Finset.range J) : Q.real (E i) ≤ discountStep k * grid i^k := by
    have h := Finset.mem_range.mp hi
    exact W₀.down (epoch_nn h) (epoch_anti J (Nat.le_succ i)) (epoch_mem h.le).2
      (mul_pos (discountStep_pos hk) (rpow_pos_of_pos (grid_pos i) k)).le
  refine le_trans ?_ ((measureReal_biUnion_finset_le (μ := Q) (Finset.range J) E).trans
    ((Finset.sum_le_sum hi).trans (drop_sum J k)))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hn
  by_contra hu
  exact hn (fun i h => of_not_not (fun he => hu (mem_iUnion₂.mpr
    ⟨i,Finset.mem_range.mpr h,he⟩)))

def AtGrid (D₀ : ℝ → Ω → ℝ) (J : ℕ) (b c : ℝ) (ω : Ω) :=
  ∀ i ≤ J, c*grid i^b ≤ D₀ (epoch J i) ω

def LowerPath (D₀ : ℝ → Ω → ℝ) (J : ℕ) (β c : ℝ) (ω : Ω) :=
  ∀ v ∈ Icc (0:ℝ) (1-grid J), c*(grid J+v)^β ≤ D₀ v ω

def safe (b β c : ℝ) := discountStep (β-b)*c*(1/2:ℝ)^b
lemma safe_pos (hβ : b < β) (hc : 0 < c) : 0 < safe b β c :=
  mul_pos (mul_pos (discountStep_pos (sub_pos.mpr hβ)) hc) (by positivity)

lemma epoch_cover (hr : r ∈ Icc (0:ℝ) (1-grid J)) :
    r = 0 ∨ ∃ i < J, r ∈ Icc (epoch J (i+1)) (epoch J i) := by
  rcases hr.1.eq_or_lt with e|e
  · exact .inl e.symm
  right
  have he : ∀ l ≤ J, r ≤ epoch J l → ∃ i < J, r ∈ Icc (epoch J (i+1)) (epoch J i) := by
    intro l hl
    induction hl using Nat.decreasingInduction with
    | self => rw [epoch_last]; exact fun h => (e.not_ge h).elim
    | of_succ l hl ih =>
      intro hv
      rcases le_total r (epoch J (l+1)) with h|h
      · exact ih h
      exact ⟨l,hl,h,hv⟩
  exact he 0 (Nat.zero_le _) (by simpa only [epoch_zero] using hr.2)

omit m in
lemma combine {ω : Ω} (hb : 0 < b) (hβ : b < β) (hc : 0 < c)
    (hi : AtGrid D₀ J b c ω) (hd : Drops D₀ J (β-b) ω) :
    LowerPath D₀ J β (safe b β c) ω := by
  intro r hr
  have hp := safe_pos hβ hc
  rcases epoch_cover hr with he|⟨i,hi',he⟩
  · subst r
    rw [add_zero]
    have ht := hi J le_rfl
    rw [epoch_last] at ht
    refine le_trans (b := c*grid J^b) ?_ ht
    have hs : safe b β c ≤ c := by
      apply (mul_le_of_le_one_right (mul_pos (discountStep_pos (sub_pos.mpr hβ)) hc).le
        (rpow_le_one (by norm_num) (by norm_num) hb.le)).trans
      exact mul_le_of_le_one_left hc.le (by
        unfold discountStep
        linarith [rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/2) (β-b)])
    exact mul_le_mul hs (rpow_le_rpow_of_exponent_ge (grid_pos _) (grid_le _) hβ.le)
      (rpow_pos_of_pos (grid_pos _) _).le hc.le
  · have hl : grid J+r ≤ grid i := by unfold epoch at he; linarith [he.2]
    have hn := add_nonneg (grid_pos J).le hr.1
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow hn hl (hb.trans hβ).le) hp.le).trans ?_
    apply le_trans _ (hd i hi' r he)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hi _ hi')
      (mul_pos (discountStep_pos (sub_pos.mpr hβ)) (rpow_pos_of_pos (grid_pos i) _)).le)
    rw [safe,grid_succ_pow,show grid i^β = grid i^(β-b)*grid i^b by
      rw [← rpow_add (grid_pos i),sub_add_cancel]]
    exact le_of_eq (by ring)

omit [IsProbabilityMeasure P] in
lemma Backed.interpolate (W₀ : Backed P ℱ Q D₀ m₀) (hb : 0 < b) (hβ : b < β)
    (hc : 0 < c) (hi : Likely Q ε (AtGrid D₀ J b c)) :
    Likely Q (ε+1/50) (LowerPath D₀ J β (safe b β c)) :=
  (hi.and (W₀.drops J (sub_pos.mpr hβ))).mono fun _ h => combine hb hβ hc h.1 h.2

end StableHeat.Growth

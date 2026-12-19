import StableHeat.Chain.Clock

/-! Geometric decay of the products of the compensated errors. -/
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


lemma cross_scalar (hl : L ∈ Ioc (0:ℝ) 1) (hu : |x| ≤ 2) (hv : |y+z| ≤ L^2) :
    L*(x*y) ≤ z^2+3*L^2 := by
  have hh : |y| ≤ L^2+|z| := by
    simpa using (abs_sub (y+z) z).trans (add_le_add_left hv (abs z))
  have hi : x*y ≤ 2*(L^2+|z|) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hu hh (abs_nonneg _) (by norm_num))
  refine (mul_le_mul_of_nonneg_left hi hl.1.le).trans ?_
  nlinarith only [sq_nonneg (|z| - L),sq_abs z,mul_le_of_le_one_left (sq_nonneg L) hl.2]

lemma Watch.cross (W₀ : Watch P ℱ T h δ b D₀) (hj : j ≤ J) (ht : epoch J j ≤ T)
    (hg : grid j ≤ h) (hm : Measurable[ℱ (epoch J j)] U) (hu : ∀ᵐ ω ∂P, |U ω| ≤ 2) :
    (∫ ω, U ω * suffix P ℱ D₀ J j ω ∂P) ≤ 11*√(grid j/h) := by
  let L := √(grid j/h)
  have hh := W₀.hh
  have hp : 0 < grid j/h := div_pos (grid_pos _) hh
  have hr : L^2 = grid j/h := sq_sqrt hp.le
  have hl : L ∈ Ioc (0:ℝ) 1 :=
    ⟨sqrt_pos.mpr hp,sqrt_le_one.mpr ((div_le_one hh).mpr hg)⟩
  have he : epoch J j/h ≤ L^2 := by
    rw [hr]
    exact div_le_div_of_nonneg_right (epoch_le J j) hh.le
  have h₁ := bounded_lp ((hm.mono (ℱ.le _) le_rfl)) hu
  have h₂ := W₀.lp ⟨epoch_nn hj,ht⟩
  have h₃ := h₂.sub (memLp_const b)
  have hi : Integrable (fun ω => (D₀ (epoch J j) ω - b)^2) P :=
    (memLp_two_iff_integrable_sq h₃.aestronglyMeasurable).mp h₃
  have hk : Integrable (fun ω => U ω * suffix P ℱ D₀ J j ω) P :=
    h₁.integrable_mul (W₀.suffix_lp hj ht)
  have hb : (∫ ω, L*(U ω * suffix P ℱ D₀ J j ω) ∂P) ≤
      ∫ ω, (D₀ (epoch J j) ω - b)^2+3*L^2 ∂P := by
    refine integral_mono_ae (hk.const_mul _) (hi.add (integrable_const _)) ?_
    filter_upwards [hu,W₀.correction hj ht] with ω hω hw
    apply cross_scalar hl hω
    rw [← neg_sub b,← sub_eq_add_neg]
    exact hw.trans ((mul_le_of_le_one_left (div_nonneg (epoch_nn hj) hh.le) W₀.err.2).trans he)
  rw [integral_const_mul,integral_add hi (integrable_const _),integral_const,probReal_univ,
    one_smul] at hb
  change _ ≤ 11*L
  apply le_of_mul_le_mul_left _ hl.1
  linarith only [hb,W₀.moment _ ⟨epoch_nn hj,ht⟩,he]

def decayStep := (1/2:ℝ)^((1:ℝ)/2)
lemma decay_mem : decayStep ∈ Ioo (0:ℝ) 1 := by
  unfold decayStep
  exact ⟨by positivity,rpow_lt_one (by norm_num) (by norm_num) (by norm_num)⟩

variable {B₀ : ℕ → ℝ} {D₁ : ℕ → ℝ → Ω → ℝ}

def errorRow (P : Measure Ω) (ℱ : Filtration ℝ m) (D₁ : ℕ → ℝ → Ω → ℝ) (J i : ℕ) :=
  suffix P ℱ (D₁ i) J (i+1)

lemma watch_array
    (hw : ∀ i < J, Watch P ℱ (epoch J (i+1)) (grid (i+1)) δ (B₀ i) (D₁ i)) :
    Fluct P (errorRow P ℱ D₁ J) J 11 decayStep := by
  refine ⟨fun i hi => (hw i hi).suffix_lp hi le_rfl,by norm_num,decay_mem,?_⟩
  intro i j hij hj
  have h₁ := hw i (hij.trans_lt hj)
  have h₂ := hw j hj
  have hm := h₂.suffix_read (J := J) (j := j+1) le_rfl
  have hl := Nat.add_le_add_right hij 1
  unfold errorRow
  rw [h₁.past_product hl hj le_rfl hm (h₂.suffix_lp hj le_rfl)]
  have he := h₁.cross hj (epoch_anti J hl) (grid_anti hl) hm (h₂.suffix_bound hj le_rfl)
  rw [sqrt_eq_rpow,grid_ratio _ hij] at he
  exact he

end StableHeat.Growth

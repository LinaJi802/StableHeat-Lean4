import StableHeat.Switch.First

/-! Null events stay null for almost every insertion and its switched partner. -/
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

lemma ae_insert {P : World → Prop} (h : ∀ᵐ ω ∂base a, P ω) :
    ∀ᵐ p ∂intensity a, ∀ᵐ ω ∂base a, P (mark a ω p) := by
  obtain ⟨S,hs,hm,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let f := fun ω => flag (ω ∈ S)
  have hf : Measurable f := mflag (I := fun ω => ω ∈ S) hm
  have he : counts a (fun ω _ => f ω) = 0 := by
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (lintegral_zero ..)
    filter_upwards [ae_iff.mpr (show base a {ω | ¬ ω ∉ S} = 0 by simpa)]
      with ω hw
    simp [f,no hw]
  have hg : Measurable (fun i : Mark × World => f (mark a i.2 i.1)) :=
    hf.comp (madd _ measurable_snd measurable_fst)
  rw [counts_eq a (X := fun ω _ => f ω) (hf.comp measurable_fst)] at he
  filter_upwards [(lintegral_eq_zero_iff hg.lintegral_prod_right').mp he] with p hp
  have hi : Measurable fun ω => f (mark a ω p) := hf.comp (madd _ measurable_id' measurable_const)
  filter_upwards [(lintegral_eq_zero_iff hi).mp hp] with ω hw
  by_contra hn
  change flag (mark a ω p ∈ S) = 0 at hw
  exact one_ne_zero ((yes (hs hn)).symm.trans hw)

lemma sw_integral (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (j)
    {f : Mark → ℝ≥0∞} (hm : Measurable f) :
    (∫⁻ p, flag (valid a j p)*f (swPoint a j p) ∂intensity a) =
      ∫⁻ p, flag (valid a j p)*f p ∂intensity a := by
  have hv := mflag (mvalid a j measurable_id')
  rw [split_mark a (f := fun p => flag (valid a j p)*f (swPoint a j p)) (hv.mul (hm.comp (msw ..))),
    split_mark a (f := fun p => flag (valid a j p)*f p) (hv.mul hm)]
  refine lintegral_congr fun v => ?_
  have hi : Measurable fun z => f (v.1,v.2,z) :=
    hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id'))
  by_cases he : v ∈ slab
  · simp only [valid,he,Prod.mk.eta,true_and,swPoint]
    rw [flag_set _ (I := fun z => z ∈ band a j) (mband a j),
      flag_set _ (I := fun z => z ∈ band a j) (mband a j)]
    exact flip_integral ha hl j hi
  simp only [valid,Prod.mk.eta,he,false_and,no (not_false),zero_mul]

lemma ae_swap (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (j)
    {P : Mark → Prop} (h : ∀ᵐ p ∂intensity a, P p) :
    ∀ᵐ p ∂intensity a, valid a j p → P (swPoint a j p) := by
  obtain ⟨S,hs,hm,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hf : Measurable fun p => flag (p ∈ S) := mflag (I := fun p => p ∈ S) hm
  have he := sw_integral ha hl j hf
  have hi : (∫⁻ p, flag (valid a j p)*flag (p ∈ S) ∂intensity a) = 0 := by
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (lintegral_zero ..)
    filter_upwards [ae_iff.mpr (show intensity a {p | ¬ p ∉ S} = 0 by simpa)] with p hp
    rw [no hp,mul_zero]
  have hg := (mflag (mvalid a j measurable_id')).mul (hf.comp (msw a j))
  filter_upwards [(lintegral_eq_zero_iff hg).mp (he.trans hi)] with p hp hv
  by_contra hn
  change flag (valid a j p)*flag (swPoint a j p ∈ S) = 0 at hp
  rw [yes hv,yes (hs hn),one_mul] at hp
  exact one_ne_zero hp

def Alternatives (a : ℝ) (j : ℕ) (P : World → Prop) (ω : World) (p : Mark) :=
  P (mark a ω p) ∧ P (mark a ω (hiPoint a j p)) ∧ P (mark a ω (loPoint a j p))

lemma ae_alternatives (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (j)
    {P : World → Prop} (h : ∀ᵐ ω ∂base a, P ω) :
    ∀ᵐ p ∂intensity a, valid a j p → ∀ᵐ ω ∂base a, Alternatives a j P ω p := by
  filter_upwards [ae_insert h,ae_swap ha hl j (ae_insert h)] with p hp hq hv
  filter_upwards [hp,hq hv] with ω h₁ h₂
  refine ⟨h₁,?_⟩
  rcases (hv.sw (zero_lt_one.trans ha.1) hl).2.2.2 with ⟨he,he'⟩|⟨he,he'⟩
  · rw [he] at h₁
    rw [he'] at h₂
    exact ⟨h₁,h₂⟩
  rw [he] at h₁
  rw [he'] at h₂
  exact ⟨h₂,h₁⟩

end StableHeat.Selection

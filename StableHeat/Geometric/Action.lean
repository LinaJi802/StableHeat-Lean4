import StableHeat.Geometric.Regularize
import StableHeat.Ito.Mild
import StableHeat.Heat.Slopes

/-! Computing the two scalar compensators for a difference quotient. -/
noncomputable section
namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory SPDE Heat
open SPDE.Dynkin (root root_nonneg)
variable {a δ : ℝ} {b φ ψ : ℝ → ℝ}

def raise (a : ℝ) (φ : ℝ → ℝ) := fun y => φ y^a
def linear (a : ℝ) (φ ψ : ℝ → ℝ) := fun y => a * φ y^(a-1) * ψ y
def addTest (δ : ℝ) (φ ψ : ℝ → ℝ) := fun y => φ y + δ * ψ y

lemma add_data (hφ : Data φ) (hψ : Data ψ) (hd : 0 ≤ δ) : Data (addTest δ φ ψ) :=
  ⟨hφ.toBB.add (hψ.toBB.scale _),fun _ => add_nonneg (hφ.nn _) (mul_nonneg hd (hψ.nn _))⟩

lemma linear_bb (ha : 1 < a) (hφ : Data φ) (hψ : Data ψ) : BB (linear a φ ψ) := by
  have h := (hφ.toBB.pow (sub_nonneg.mpr ha.le) hφ.nn).scale a
  obtain ⟨C,hC⟩ := h.bound
  obtain ⟨B,hB⟩ := hψ.bound
  exact ⟨h.meas.mul hψ.meas,C*B,fun _ => Jet.abs_product (hC _) (hB _)⟩

lemma convex_pair (ha : 1 < a) (hd : 0 < δ) (hb : Slice b)
    (hφ : Data φ) (hψ : Data ψ) :
    pair b (raise a φ) + δ*pair b (linear a φ ψ) ≤ pair b (raise a (addTest δ φ ψ)) := by
  have h₀ := (zero_lt_one.trans ha).le
  have h₁ := add_data hφ hψ hd.le
  have hi := hb.integral (hφ.toBB.pow h₀ hφ.nn)
  have hj := hb.integral (linear_bb ha hφ hψ)
  have hk := hb.integral (h₁.toBB.pow h₀ h₁.nn)
  unfold pair raise
  rw [← integral_const_mul,← integral_add hi (hj.const_mul _)]
  apply integral_mono (hi.add (hj.const_mul _)) hk
  intro y
  have h := slope_convex ha (hφ.nn y) (le_add_of_nonneg_right (mul_nonneg hd.le (hψ.nn y)))
  simp only [add_sub_cancel_left] at h
  simp only [addTest, linear,Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_left h (hb.nn y)]

def hit (a : ℝ) (φ b : ℝ → ℝ) (z : ℝ × ℝ) := φ z.1 * root a (b z.1) * z.2
def jumps (a : ℝ) (φ b : ℝ → ℝ) (z : ℝ × ℝ) := Poisson.κ (hit a φ b z)
def spatial (a : ℝ) := (volume : Measure ℝ).prod (nu a)
instance (a : ℝ) : SigmaFinite (spatial a) := by unfold spatial; infer_instance

lemma jump_mean (ha : a ∈ Ioo (1:ℝ) 2) (hb : Slice b) (hφ : Data φ) :
    Integrable (jumps a φ b) (spatial a) ∧
      (∫ z, jumps a φ b z ∂spatial a) = pair b (raise a φ) := by
  have hm : Measurable (jumps a φ b) :=
    (show Continuous Poisson.κ by unfold Poisson.κ; fun_prop).measurable.comp
      (((hφ.meas.comp measurable_fst).mul
        ((hb.meas.comp measurable_fst).pow_const (1/a))).mul measurable_snd)
  have he (y) : (∫ z, jumps a φ b (y,z) ∂nu a) = b y * (φ y)^a := by
    rw [mul_comm]
    simp only [jumps,hit,root,Poisson.κ]
    exact Levy.cancels (v := φ y) (u := b y) ha (hφ.nn y) (hb.nn y)
  have hi : Integrable (jumps a φ b) (spatial a) := by
    rw [spatial,integrable_prod_iff hm.aestronglyMeasurable]
    constructor
    · filter_upwards with y
      change Integrable (fun z => Poisson.κ (φ y * root a (b y) * z)) (nu a)
      exact Ito.κ_int ha (mul_nonneg (hφ.nn y) (root_nonneg _ (hb.nn y)))
    · have hnn (p) : 0 ≤ jumps a φ b p := Poisson.κ_nn _
      simp only [Real.norm_eq_abs,abs_of_nonneg (hnn _),he]
      exact hb.integral (hφ.toBB.pow (zero_lt_one.trans ha.1).le hφ.nn)
  refine ⟨hi,?_⟩
  rw [spatial,integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ he)

variable {ι : Type*} {i k : ι} {x d : Jet.Vec ι} {j : ℝ × ℝ → Jet.Vec ι}

theorem quotient_super (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < δ) (hb : Slice b)
    (hφ : Data φ) (hψ : Data ψ) (hi : d i = pair b (raise a φ)) (hk : d k = pair b (linear a φ ψ))
    (h₁ : ∀ z, j z i = hit a φ b z) (h₂ : ∀ z, j z k = hit a ψ b z) :
    Super (spatial a) (test δ i k) x d j := by
  obtain ⟨hm,hM⟩ := jump_mean ha hb hφ
  obtain ⟨hn,hN⟩ := jump_mean ha hb (add_data hφ hψ hd.le)
  let u := exp (-x i)
  let v := exp (-(x i+δ*x k))
  have he (z) : (test δ i k).rem x (j z) = (u*jumps a φ b z - v*jumps a (addTest δ φ ψ) b z)/δ := by
    have hj : j z i+δ*j z k = hit a (addTest δ φ ψ) b z := by
      rw [h₁,h₂]; unfold hit addTest; ring
    rw [test_rem,hj,h₁]
    rfl
  have hv : 0 ≤ v := (exp_pos _).le
  refine ⟨by simp_rw [he]; exact ((hm.const_mul u).sub (hn.const_mul v)).div_const δ,?_⟩
  simp_rw [he]
  rw [integral_div,integral_sub (hm.const_mul _) (hn.const_mul _),integral_const_mul,
    integral_const_mul,hM,hN,test_dir,hi,hk,← add_div]
  apply div_nonpos_of_nonpos_of_nonneg _ hd.le
  unfold u v at *
  linarith only [mul_le_mul_of_nonneg_left (convex_pair ha.1 hd hb hφ hψ) hv]

end StableHeat.Geometric

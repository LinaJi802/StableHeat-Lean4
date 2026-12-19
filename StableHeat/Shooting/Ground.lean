import StableHeat.Shooting.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A positive finite-energy eigenfunction

Shoot the logarithmic derivative with the eigenvalue as free parameter.
The two endpoint parameters are zero and the maximum of the potential.
-/
noncomputable section
namespace StableHeat.Shooting
open Real Set Filter Topology MeasureTheory

structure Ground (V : ℝ → ℝ) (l : ℝ) where
  u : ℝ → ℝ
  u0 : u 0 = 0
  bounds : Bounds u (V 0 + 1) (V 0)
  ode : ∀ x ≥ 0, HasDerivAt u (2*(V x-l)+(x-u x)*u x) x

theorem ground_exists {V : ℝ → ℝ} (hc : Continuous V) (hp : ∀ x ≥ 0, 0 ≤ V x)
    (ha : AntitoneOn V (Ici 0)) :
    ∃ l ∈ Icc (0:ℝ) (V 0), Nonempty (Ground V l) := by
  have h0 := hp _ le_rfl
  let P : Problem := ⟨V,hc,V 0,V 0+1,h0,by linarith⟩
  let u := fun l => P.U 0 l 0
  let q := fun l => P.source 0 l 0
  have qeq (l : ℝ) (hl : l ∈ Icc (0:ℝ) (V 0)) (t : ℝ) (ht : 0 ≤ t) :
      q l t = V t - l := by
    unfold q Problem.source
    rw [P.w_zero (.inr rfl) ht,clip_zero le_rfl,clip_eq hl.1 (show l ≤ P.C from hl.2),zero_add]
  have ric (l) : Riccati (u l) (q l) (V 0 + 1) := P.riccati _ _ _
  have con : ∀ t ≥ (0:ℝ), Continuous (fun l => u l t) :=
    fun t ht => P.continuous_all ht continuous_const continuous_id continuous_const 3
  have dec (l) (hl : l ∈ Icc (0:ℝ) (V 0)) : AntitoneOn (q l) (Ici 0) := by
    intro x hx y hy hxy
    rw [qeq l hl x hx,qeq l hl y hy]
    exact sub_le_sub (ha hx hy hxy) le_rfl
  have bounds (l) (hl : l ∈ Icc (0:ℝ) (V 0)) (t) (ht : 0 ≤ t) :
      -V 0 ≤ q l t ∧ 2*q l t ≤ 1+(V 0+1)^2 := by
    rw [qeq l hl t ht]
    have h : V t ≤ V 0 := ha self_mem_Ici ht ht
    constructor <;> nlinarith [hp t ht,hl.1,hl.2]
  obtain ⟨l,hl,hb⟩ := select h0 (fun l _ => ric l) con dec bounds (by
    intro t ht
    right
    constructor
    · apply (ric (V 0)).nonpos _ ht
      intro x hx
      rw [qeq _ (right_mem_Icc.mpr h0) x hx]
      exact sub_nonpos.mpr (ha self_mem_Ici hx hx)
    · apply (ric 0).nonneg _ ht
      intro x hx
      rw [qeq _ (left_mem_Icc.mpr h0) x hx,sub_zero]
      exact hp x hx)
  refine ⟨l,hl,⟨⟨u l,(ric l).init,hb,?_⟩⟩⟩
  intro x hx
  rw [← qeq l hl x hx]
  exact (ric l).actual hx (hb.nonneg x hx) (hb.upper x hx)

namespace Ground
variable {V : ℝ → ℝ} {l : ℝ} (G : Ground V l)

def primitive (x : ℝ) := ∫ t in (0:ℝ)..x, G.u |t|
def g (x : ℝ) := exp (G.primitive x)
def v (x : ℝ) := G.u x * G.g x

lemma g_pos (x : ℝ) : 0 < G.g x := exp_pos _
@[simp] lemma g_zero : G.g 0 = 1 := by simp [g,primitive]
@[simp] lemma v_zero : G.v 0 = 0 := by simp [v,G.u0]

lemma dg (x : ℝ) (hx : 0 ≤ x) : HasDerivAt G.g (G.v x) x := by
  have hc : Continuous (fun t : ℝ => G.u |t|) :=
    continuous_iff_continuousAt.mpr fun t =>
      (G.ode _ (abs_nonneg t)).continuousAt.comp (continuous_abs.continuousAt)
  have hd : HasDerivAt G.primitive (G.u |x|) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [abs_of_nonneg hx] at hd
  exact hd.exp.congr_deriv (mul_comm _ _)

lemma dv (x : ℝ) (hx : 0 ≤ x) : HasDerivAt G.v (x*G.v x+2*(V x-l)*G.g x) x := by
  refine ((G.ode x hx).mul (G.dg x hx)).congr_deriv ?_
  unfold v
  ring

lemma growth : ∃ C > 0, ∀ t ≥ 0, G.g t ≤ C*exp (t^2/8) := by
  let c : ℝ := 1/4
  have hc : 0 < c := by norm_num [c]
  have hc' : c < 1 := by norm_num [c]
  have h2 := mul_pos hc (sub_pos.mpr hc')
  obtain ⟨R,hR,hR'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) (α := ℝ)).eventually
      (eventually_gt_atTop ((2*V 0+c)/(c*(1-c)))))).exists
  have h3 : 2*V 0+c < c*(1-c)*R^2 := (div_lt_iff₀' h2).mp hR'
  let f := fun x => G.g x * exp ((-1/8)*x^2)
  have df (x) (hx : 0 ≤ x) := (G.dg x hx).mul (dexp_quad (-1/8) x)
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR)
    (f := f) (fun t ht => (df t ht.1).continuousAt.continuousWithinAt)
  refine ⟨f z, mul_pos (G.g_pos z) (exp_pos _), fun t ht => ?_⟩
  rw [← div_le_iff₀ (exp_pos _),div_eq_mul_inv,←exp_neg,
    show -(t^2/8) = (-1/8)*t^2 by ring]
  rcases le_total t R with h | h
  · exact hmax (show t ∈ Icc (0:ℝ) R from ⟨ht,h⟩)
  apply le_trans _ (hmax (right_mem_Icc.mpr hR))
  apply neg_le_neg_iff.mp
  refine inc_of_hasDeriv h (f := fun x => -f x)
    (fun x hx => (df x (hR.trans hx.1)).neg.continuousAt.continuousWithinAt) ?_
  intro x hx
  have x0 := hR.trans hx.1.le
  refine ⟨_,(df x x0).neg,?_⟩
  have h4 := G.bounds.slope c hc hc' x x0 (h3.trans_le
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hR x0).mpr hx.1.le) h2.le))
  have h5 := mul_le_mul_of_nonneg_right h4 (mul_pos (G.g_pos x) (exp_pos ((-1/8)*x^2))).le
  unfold c at h5
  unfold v
  linarith

lemma finite : IntegrableOn (energy G.g G.v) (Ici 0) := by
  obtain ⟨C,hC,h⟩ := G.growth
  let K := |V 0|+1
  have hK : 1 ≤ K := le_add_of_nonneg_left (abs_nonneg _)
  apply energy_of_slow (C := K*C)
    (fun x hx => (G.dg _ hx).continuousAt.continuousWithinAt)
    (fun x hx => (G.dv _ hx).continuousAt.continuousWithinAt)
  · intro x hx
    rw [abs_of_pos (G.g_pos x),slow]
    apply (h _ hx).trans
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have h₁ := le_mul_of_one_le_left hC.le hK
    exact h₁.trans (le_mul_of_one_le_right (hC.le.trans h₁) (by linarith))
  · intro x hx
    have hn := G.bounds.nonneg _ hx
    have hu : G.u x ≤ K*(1+x) := by
      have e := G.bounds.upper _ hx
      unfold K
      nlinarith [abs_nonneg (V 0),le_abs_self (V 0)]
    rw [v, abs_of_nonneg (mul_nonneg hn (G.g_pos x).le),slow]
    apply (mul_le_mul hu (h x hx) (G.g_pos x).le (hn.trans hu)).trans_eq
    ring

def toMode : Mode V l where
  g := G.g
  v := G.v
  pos := fun t _ => G.g_pos t
  flat := G.v_zero
  eqn := ⟨fun t ht => (G.dg t ht).hasDerivWithinAt,fun t ht => (G.dv t ht).hasDerivWithinAt⟩
  finite := G.finite

end Ground

theorem ground_for_profile {a : ℝ} (P : Profile a) :
    ∃ l ∈ Icc (0:ℝ) (P.W 0), Nonempty (Ground P.W l) :=
  ground_exists P.continuous_W (fun x _ => (P.W_pos x).le) (fun _ hx _ hy h =>
    mul_le_mul_of_nonneg_left (P.w_anti hx hy h) (by linarith [P.range_a.1]))

end StableHeat.Shooting

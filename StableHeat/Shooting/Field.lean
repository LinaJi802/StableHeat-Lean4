import StableHeat.Shooting.Evolution

/-!
# A common bounded vector field for the two shooting problems

Coordinates 0 and 1 are frozen coefficients. Coordinate 2 represents the
profile raised to the power α−1, and coordinate 3 the Riccati variable.
Setting coordinates 0 and 2 to zero also gives the ground-state shooting ODE.
-/
noncomputable section
namespace StableHeat.Shooting
open Set Filter Topology Metric Real
open scoped NNReal

abbrev State := Fin 4 → ℝ

def clip (b x : ℝ) := max 0 (min b x)

lemma clip_nonneg (b x : ℝ) : 0 ≤ clip b x := le_max_left _ _
lemma clip_le {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : clip b x ≤ b := max_le hb (min_le_left _ _)
lemma clip_eq {b x : ℝ} (h : 0 ≤ x) (h' : x ≤ b) : clip b x = x := by
  rw [clip,min_eq_right h',max_eq_right h]
lemma clip_zero {b x : ℝ} (h : x ≤ 0) : clip b x = 0 :=
  max_eq_left ((min_le_right _ _).trans h)
lemma clip_top {b x : ℝ} (h : 0 ≤ b) (h' : b ≤ x) : clip b x = b := by
  rw [clip,min_eq_left h',max_eq_right h]
lemma clip_mono {x y : ℝ} (b : ℝ) (h : x ≤ y) : clip b x ≤ clip b y :=
  max_le_max le_rfl (min_le_min le_rfl h)
lemma clip_lip (b : ℝ) : LipschitzWith 1 (clip b) := by
  unfold clip
  simpa [Function.id_def] using (LipschitzWith.const (α := ℝ) (0:ℝ)).max
    ((LipschitzWith.const (α := ℝ) b).min LipschitzWith.id)

def polynomial (x : (ℝ × ℝ) × State) : State :=
  let t := x.1.1
  let V := x.1.2
  let z := x.2
  ![0,0,z 0 * (z 3 - t) * z 2, 2*(z 2+V-z 1) + (t-z 3)*z 3]

lemma smooth : ContDiff ℝ 1 polynomial := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [polynomial] <;> fun_prop

structure Problem where
  V : ℝ → ℝ
  cont : Continuous V
  C : ℝ
  K : ℝ
  c0 : 0 ≤ C
  k0 : 0 ≤ K

namespace Problem
variable (P : Problem)

def cut (t : ℝ) (z : State) (i : Fin 4) : ℝ :=
  clip (if i = 3 then t+P.K else P.C) (z i)

def field (t : ℝ) (z : State) := polynomial ((t,P.V t),P.cut t z)

theorem regular : Regular P.field := by
  constructor
  · intro z
    have c : Continuous fun t => P.cut t z := by
      apply continuous_pi
      intro i
      unfold cut clip
      by_cases h : i = 3 <;> simp only [h,ite_true,ite_false] <;> fun_prop
    exact smooth.continuous.comp ((continuous_id.prodMk P.cont).prodMk c)
  intro T hT
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (P.cont.continuousOn (s := Icc (-1:ℝ) (T+1)))
  let R := T+1+|L|+P.C+P.K
  have p := P.c0
  have q := P.k0
  have hR : 0 ≤ R := by unfold R; positivity
  let B := closedBall (0:(ℝ × ℝ) × State) R
  have hb : IsCompact B := isCompact_closedBall _ _
  obtain ⟨M,hM⟩ := hb.exists_bound_of_continuousOn smooth.continuous.continuousOn
  obtain ⟨D,hD⟩ := smooth.contDiffOn.exists_lipschitzOnWith (s := B)
    (by norm_num) (convex_closedBall _ _) hb
  refine ⟨⟨|M|,abs_nonneg _⟩,D,?_⟩
  intro t ht
  let pair := fun z => ((t,P.V t),P.cut t z)
  have incl (z : State) : pair z ∈ B := by
    rw [show B = _ from rfl,mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def]
    refine max_le (max_le ?_ ?_) ?_
    · rw [Real.norm_eq_abs,abs_le]
      unfold R
      constructor <;> linarith [ht.1,ht.2,abs_nonneg L]
    · unfold R
      linarith [hL t ht,le_abs_self L]
    rw [pi_norm_le_iff_of_nonneg hR]
    intro i
    change ‖P.cut t z i‖ ≤ R
    unfold cut
    rw [Real.norm_eq_abs,abs_of_nonneg (clip_nonneg _ _)]
    unfold clip R
    refine max_le (by positivity) ((min_le_left _ _).trans ?_)
    split <;> linarith [abs_nonneg L,ht.2]
  refine ⟨fun z => (hM (pair z) (incl z)).trans (le_abs_self M),?_⟩
  have lip : LipschitzWith 1 (P.cut t) := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    simp only [NNReal.coe_one,one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    refine le_trans ?_ (dist_le_pi_dist z w i)
    simpa only [cut,NNReal.coe_one,one_mul] using
      (clip_lip (if i = 3 then t+P.K else P.C)).dist_le_mul (z i) (w i)
  have hl : LipschitzWith 1 pair := by
    simpa [pair] using (LipschitzWith.const (α := State) (t,P.V t)).prodMk lip
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  apply (hD.dist_le_mul _ (incl z) _ (incl w)).trans
  exact mul_le_mul_of_nonneg_left (by simpa using hl.dist_le_mul z w) D.coe_nonneg

def initial (b r v : ℝ) : State := ![b,r,v,0]

def Y (b r v : ℝ) : ℝ → State := P.regular.flow (initial b r v)
def W (b r v : ℝ) (t : ℝ) := P.Y b r v t 2
def U (b r v : ℝ) (t : ℝ) := P.Y b r v t 3
variable (b r v : ℝ)

@[simp] lemma initial_Y : P.Y b r v 0 = initial b r v := P.regular.init _
@[simp] lemma initial_W : P.W b r v 0 = v := by simp [W, initial]
@[simp] lemma initial_U : P.U b r v 0 = 0 := by simp [U, initial]

lemma dY {t : ℝ} (ht : 0 ≤ t) (i : Fin 4) : HasDerivAt (fun s => P.Y b r v s i)
    (P.field t (P.Y b r v t) i) t :=
  hasDerivAt_pi.mp (P.regular.derivative _ _ ht) i

lemma frozen {t : ℝ} (ht : 0 ≤ t) (i : Fin 4) (hi : i < 2) :
    P.Y b r v t i = initial b r v i := by
  rcases ht.eq_or_lt with he | h
  · rw [← he,P.initial_Y]
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (fun y => P.Y b r v y i) (fun _ => 0) h
    (fun y hy => (P.dY b r v hy.1 i).continuousAt.continuousWithinAt)
    (by
      intro y hy
      apply (P.dY b r v hy.1.le i).congr_deriv
      fin_cases i <;> first | rfl | simp at hi)
  rw [P.initial_Y,eq_div_iff (sub_pos.mpr h).ne'] at he
  linarith

lemma dW {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (P.W b r v)
      (clip P.C b * (clip (t+P.K) (P.U b r v t)-t) * clip P.C (P.W b r v t)) t := by
  apply (P.dY b r v ht 2).congr_deriv
  simp [field,polynomial,cut,W,U,P.frozen b r v ht 0 (by decide),initial]

lemma dU {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (P.U b r v)
      (2*(clip P.C (P.W b r v t)+P.V t-clip P.C r) +
        (t-clip (t+P.K) (P.U b r v t))*clip (t+P.K) (P.U b r v t)) t := by
  apply (P.dY b r v ht 3).congr_deriv
  simp [field,polynomial,cut,W,U,P.frozen b r v ht 1 (by decide),initial]

end Problem
end StableHeat.Shooting

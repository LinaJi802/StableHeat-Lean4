import StableHeat.Regular.Test

/-! Integrating a test along a killed heat segment and adding trajectories. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ} {b r w z y : ℝ} {X Y : ℝ → State}

def slope (a d : ℝ) (F G : ℝ → ℝ → ℝ) (X : ℝ → State) (r : ℝ) :=
  eval (X r) (G r) - kill a d * eval (X r) (F r)

structure Line (a d s t : ℝ) (F G : ℝ → ℝ → ℝ) (X : ℝ → State) (z : ℝ) : Prop where
  int : IntegrableOn (slope a d F G X) (Ioc s t)
  inc : eval (X t) (F t) - eval (X s) (F s) = (∫ r in Ioc s t, slope a d F G X r) + z

lemma Line.congr (h : Line a d s t F G X z) (hst : s ≤ t)
    (he : ∀ r ∈ Icc s t, X r = Y r) : Line a d s t F G Y z := by
  have e : EqOn (slope a d F G X) (slope a d F G Y) (Ioc s t) :=
    fun r hr => by rw [slope,slope,he r (Ioc_subset_Icc_self hr)]
  refine ⟨h.int.congr_fun e measurableSet_Ioc,?_⟩
  rw [← he _ (right_mem_Icc.mpr hst),← he _ (left_mem_Icc.mpr hst),h.inc,
    setIntegral_congr_fun measurableSet_Ioc e]

lemma eval_plus (μ ν : State) (hf : BB f) : eval (μ + ν) f = eval μ f + eval ν f :=
  integral_add_measure hf.integrable hf.integrable

@[simp] lemma eval_zero_state (f) : eval 0 f = 0 := integral_zero_measure _

lemma Line.add (h : Line a d s t F G X z) (k : Line a d s t F G Y y)
    (hm : Moving t F G) : Line a d s t F G (fun r => X r + Y r) (z+y) := by
  have he : slope a d F G (fun r => X r + Y r) = fun r =>
      slope a d F G X r + slope a d F G Y r := by
    funext r
    simp only [slope,eval_plus _ _ (hm.bb _),eval_plus _ _ (hm.bb' _)]
    ring
  constructor
  · rw [he]; exact h.int.add k.int
  · rw [he,eval_plus _ _ (hm.bb t),eval_plus _ _ (hm.bb s),integral_add h.int k.int]
    linarith only [h.inc,k.inc]

lemma Line.sum {ι : Type*} {q : ι → ℝ → State} {u : ι → ℝ} {S : Finset ι}
    (hm : Moving t F G) (h : ∀ i ∈ S, Line a d s t F G (q i) (u i)) :
    Line a d s t F G (fun r => ∑ i ∈ S, q i r) (∑ i ∈ S, u i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    constructor <;> unfold slope <;> simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj]))) hm

lemma Moving.segment (hm : Moving t F G) (a d μ) (hw : 0 ≤ w) (hb : b ≤ s) (hst : s ≤ t) :
    Line a d s t F G (fun r => beam a d μ w (r-b)) 0 := by
  let L := fun r => w * fade a d (r-b)
  let H := fun r => L r * trace μ b F r
  let R := fun r => L r * trace μ b G r - kill a d * H r
  have hl : Continuous L := by unfold L fade; fun_prop
  have hc : ContinuousOn H (Icc b t) := hl.continuousOn.mul (hm.cont μ b)
  have hd : ContinuousOn R (Icc b t) :=
    (hl.continuousOn.mul (hm.cont' μ b)).sub (continuousOn_const.mul hc)
  have h₁ (r) (hr : b ≤ r) : eval (beam a d μ w (r-b)) (F r) = H r :=
    beam_eval hw a d μ (sub_nonneg.mpr hr) (hm.bb r)
  have h₂ : EqOn R (slope a d F G (fun r => beam a d μ w (r-b))) (Ioc s t) := by
    intro r hr
    have hbr := hb.trans hr.1.le
    rw [slope,h₁ r hbr,beam_eval hw _ _ _ (sub_nonneg.mpr hbr) (hm.bb' r)]
    rfl
  have h₃ (r) (hr : r ∈ Ioo s t) : HasDerivAt H (R r) r := by
    have he : HasDerivAt L (-kill a d * L r) r := by
      refine (((((hasDerivAt_id' r).sub_const b).const_mul (-kill a d)).exp).const_mul w).congr_deriv ?_
      unfold L fade; ring
    refine (he.mul (hm.deriv μ b r ⟨hb.trans_lt hr.1,hr.2⟩)).congr_deriv ?_
    dsimp only [R,H]; ring
  have hi : IntervalIntegrable R volume s t := (hd.mono (Icc_subset_Icc_left hb)).intervalIntegrable_of_Icc hst
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hi).congr_fun h₂ measurableSet_Ioc,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc h₂,h₁ t (hb.trans hst),h₁ s hb,
    add_zero,← intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
      (hc.mono (Icc_subset_Icc_left hb)) h₃ hi]

end StableHeat.Cut

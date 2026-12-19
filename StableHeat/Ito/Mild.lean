import StableHeat.Ito.Calculus

/-! A family of nonnegative mild heat flows supplies the coordinates
for the common-noise change of variables. -/
noncomputable section
namespace StableHeat.SPDE.Ito
open Real Set Filter Topology MeasureTheory Heat Dynkin
open Jet (Vec)
variable {ι Ω : Type*} [Fintype ι] {l : Vec ι} {f g d e : ι → Surface}

lemma combo_field (l : Vec ι) (hf : ∀ i, Field (f i)) : Field (combo l f) := by
  obtain ⟨B,hB,hb⟩ := uniform hf
  refine ⟨?_,?_,?_,∑ i, |l i| * B,Finset.sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) hB,fun r y => ?_⟩
  · exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.mul (hf i).meas)
  · exact fun r => continuous_finsetSum _ fun i _ => continuous_const.mul ((hf i).space r)
  · exact fun y => continuous_finsetSum _ fun i _ => continuous_const.mul ((hf i).time y)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      Jet.abs_product le_rfl ((hb i r).norm y))

lemma combo_P (l : Vec ι) (hf : ∀ i, Field (f i)) (t r x) :
    Heat.P t (combo l f r) x = ∑ i, l i * Heat.P t (f i r) x := by
  unfold Heat.P combo
  rw [integral_finsetSum Finset.univ (fun i _ => (((hf i).bb r).integral t x).const_mul (l i))]
  simp only [integral_const_mul]

lemma combo_J (l : Vec ι) (hf : ∀ i, Field (f i)) (t x) :
    J (combo l f) t x = ∑ i, l i * J (f i) t x := by
  have he (r) : back (combo l f) t x r = ∑ i, l i * back (f i) t x r := combo_P _ hf _ _ _
  simp only [J,he]
  rw [integral_finsetSum Finset.univ (fun i _ => ((hf i).back_int t x).const_mul (l i))]
  simp only [integral_const_mul]

lemma combo_flow (hf : ∀ i, Flow (f i) (d i)) (hl : 0 ≤ l) :
    Flow (combo l f) (combo l d) := by
  have hb i := (hf i).base
  have hd i := (hf i).term
  refine ⟨combo_field l hb,combo_field l hd,fun r y =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hl i) ((hf i).nn _ _),?_⟩
  intro t ht y
  rw [combo_P l hb,combo_J l hd,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [(hf i).eqn t ht y,mul_sub]

def turn (T : ℝ) (f : ι → Surface) : ι → Surface := fun i => reverse T (f i)

lemma combo_turn (T : ℝ) (l : Vec ι) (f : ι → Surface) :
    combo l (turn T f) = reverse T (combo l f) := rfl

omit [Fintype ι] in
lemma family (hf : ∀ i, Flow (f i) (d i)) (T) : Family (turn T f) (turn T d) :=
  ⟨fun i => (hf i).base.turn _,fun i _ _ => (hf i).nn _ _,fun i => (hf i).term.turn _⟩

def zero : Surface := fun _ _ => 0
lemma zero_field : Field zero :=
  ⟨measurable_const,fun _ => continuous_const,fun _ => continuous_const,
    0,le_rfl,fun _ _ => abs_zero.le⟩
lemma zero_flow : Flow zero zero := by
  refine ⟨zero_field,zero_field,fun _ _ => le_rfl,?_⟩
  intro t ht x
  simp [zero,J,back,Heat.P]

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t T : ℝ} {N : Poisson.Noise a P ℱ}
  {u v : Density Ω} {X Y : Path Ω} {μ η : State}

theorem mild (hx : Solution N μ X u) (hy : Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : ∀ i, Flow (f i) (d i)) (hg : ∀ i, Flow (g i) (e i))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) {F : Jet.Test ι} (hF : Jet.Generated F) :
    (sample P a s t (turn T f) (turn T g) (turn T d) (turn T e) X Y u v).Law F := by
  refine calculus (hx.segment t) (hy.segment t) ha (family hf T) (family hg T) hs (hs.trans hst) ?_ hF
  intro l hl
  rw [combo_turn,combo_turn,combo_turn,combo_turn]
  exact Dynkin.mild (hx.segment t) (hy.segment t) ha (combo_flow hf hl) (combo_flow hg hl) hs hst ht

end StableHeat.SPDE.Ito

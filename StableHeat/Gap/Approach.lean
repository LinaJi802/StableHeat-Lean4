import StableHeat.Gap.Family

/-! Dominated limits in the Gaussian Hilbert space. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}
open Heat Mix
variable {T L : ℝ} {u U F : SpaceTime}


def toll (V f : ℝ → ℝ) := ∫ x, V x * f x ^ 2 ∂m

lemma toll_int (hV : Bounded V) (hf : MemLp f 2 m) :
    Integrable (fun x => V x * f x ^ 2) m := by
  have hi := square_int hf
  apply (hi.const_mul (V 0)).mono' (hV.continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul, Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f x))]
  exact mul_le_mul_of_nonneg_right (hV.bound _) (sq_nonneg _)

lemma cost_eq (hV : Bounded V) (hf : H1 f v) :
    cost V f v = 1/2 * normSq v + toll V f := by
  unfold cost integrand
  rw [integral_add ((square_int hf.v_mem).const_mul (1/2:ℝ))
    (toll_int hV hf.f_mem),integral_const_mul]; rfl

variable {ι : Type} {L : Filter ι} {A B : ι → ℝ → ℝ}

structure Approach (L : Filter ι) (A : ι → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  meas : ∀ᶠ i in L, AEStronglyMeasurable (A i) m
  major : ∃ g, MemLp g 2 m ∧ ∀ᶠ i in L, ∀ x, |A i x| ≤ g x
  tends : ∀ x, Tendsto (fun i => A i x) L (𝓝 (f x))

namespace Approach

lemma const (hf : MemLp f 2 m) (L : Filter ι) : Approach L (fun _ => f) f :=
  ⟨.of_forall fun _ => hf.aestronglyMeasurable,⟨_,hf.norm,.of_forall fun _ _ =>
    le_of_eq (Real.norm_eq_abs _).symm⟩,fun _ => tendsto_const_nhds⟩

lemma add (h : Approach L A f) (h' : Approach L B g) :
    Approach L (fun i x => A i x + B i x) (fun x => f x + g x) := by
  obtain ⟨v,hv,h₁⟩ := h.major
  obtain ⟨w,hw,h₂⟩ := h'.major
  refine ⟨?_,⟨_,hv.add hw,?_⟩,fun x => (h.tends _).add (h'.tends _)⟩
  · filter_upwards [h.meas,h'.meas] with i hi hj
    exact hi.add hj
  · filter_upwards [h₁,h₂] with i hi hj x
    exact (abs_add_le _ _).trans (add_le_add (hi _) (hj _))

lemma times (h : Approach L A f) (hV : Bounded V) :
    Approach L (fun i x => V x * A i x) (fun x => V x * f x) := by
  obtain ⟨v,hv,h₁⟩ := h.major
  refine ⟨?_,⟨_,hv.const_mul (V 0),?_⟩,fun x => (h.tends x).const_mul _⟩
  · filter_upwards [h.meas] with i hi
    exact hV.continuous.aestronglyMeasurable.mul hi
  · filter_upwards [h₁] with i hi x
    rw [abs_mul]
    exact mul_le_mul (hV.bound _) (hi x) (abs_nonneg _) ((abs_nonneg _).trans (hV.bound 0))

lemma mem (h : Approach L A f) : ∀ᶠ i in L, MemLp (A i) 2 m := by
  obtain ⟨v,hv,h₁⟩ := h.major
  filter_upwards [h.meas,h₁] with i hi h'
  exact hv.of_le hi (.of_forall fun x => by
    rw [Real.norm_eq_abs,Real.norm_eq_abs]; exact (h' x).trans (le_abs_self _))

variable [L.IsCountablyGenerated]

lemma pair (h : Approach L A f) (h' : Approach L B g) :
    Tendsto (fun i => dot (A i) (B i)) L (𝓝 (dot f g)) := by
  obtain ⟨v,hv,h₁⟩ := h.major
  obtain ⟨w,hw,h₂⟩ := h'.major
  refine tendsto_integral_filter_of_dominated_convergence (fun x => v x * w x) ?_ ?_
    (prod_int hv hw) (.of_forall fun x => (h.tends x).mul (h'.tends x))
  · filter_upwards [h.meas,h'.meas] with i hi hj
    exact hi.mul hj
  · filter_upwards [h₁,h₂] with i hi hj
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hi x) (hj x) (abs_nonneg _) ((abs_nonneg _).trans (hi _))

lemma norm (h : Approach L A f) : Tendsto (fun i => normSq (A i)) L (𝓝 (normSq f)) := by
  simpa only [dot_self] using h.pair h

lemma potential (h : Approach L A f) (hV : Bounded V) :
    Tendsto (fun i => toll V (A i)) L (𝓝 (toll V f)) := by
  simpa only [dot,toll,mul_assoc,sq] using (h.times hV).pair h

lemma project (h : Approach L A f) (hg : MemLp g 2 m) :
    Tendsto (fun i => residual g (A i)) L (𝓝 (residual g f)) :=
  h.norm.sub ((h.pair (const hg L)).pow 2)

end Approach

end StableHeat.Gap


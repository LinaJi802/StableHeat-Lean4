import StableHeat.Poisson.Adapted

/-! Stability of conditional exponential identities under concatenation and limits. -/
noncomputable section
namespace StableHeat.SPDE
open Set Real Filter Topology MeasureTheory Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {s r t a K : ℝ} {X Y V W : Ω → ℝ}

def tilt (a z : ℝ) (X V : Ω → ℝ) (ω : Ω) := exp (-(z*X ω) - z^a*V ω)

structure Exponential (a : ℝ) (P : Measure Ω) (ℱ : Filtration ℝ m)
    (s t : ℝ) (X V : Ω → ℝ) : Prop where
  nonneg : 0 ≤ᵐ[P] V
  adapted : ∀ z > 0, Measurable[ℱ t] (tilt a z X V)
  law : ∀ z > 0, UnitMean P (ℱ s) (tilt a z X V)

namespace Exponential

lemma congr [ℱ.IsComplete P] (h : Exponential a P ℱ s t X V)
    (hx : Y =ᵐ[P] X) (hv : W =ᵐ[P] V) : Exponential a P ℱ s t Y W := by
  have he (z) : tilt a z Y W =ᵐ[P] tilt a z X V := by
    filter_upwards [hx,hv] with ω h₁ h₂
    simp only [tilt,h₁,h₂]
  refine ⟨h.nonneg.trans_eq hv.symm,fun z hz => measurable_ae (he z) (h.adapted _ hz),
    fun z hz => ⟨fun _ => (exp_pos _).le,fun A hA => ?_⟩⟩
  rw [integral_congr_ae (ae_restrict_of_ae (he z))]
  exact (h.law _ hz).2 A hA

variable [IsProbabilityMeasure P]

lemma zero (a : ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ m) (s t : ℝ) :
    Exponential a P ℱ s t (fun _ => 0) (fun _ => 0) := by
  refine ⟨ae_of_all _ fun _ => le_rfl,fun _ _ => measurable_const,fun z _ => ?_⟩
  convert UnitMean.one P ℱ s using 1
  ext; simp [tilt]

lemma join (h : Exponential a P ℱ s r X V) (k : Exponential a P ℱ r t Y W)
    (hs : s ≤ r) (ht : r ≤ t) : Exponential a P ℱ s t (X+Y) (V+W) := by
  have e (z) : tilt a z (X+Y) (V+W) = fun ω => tilt a z X V ω * tilt a z Y W ω := by
    ext ω
    simp only [tilt,Pi.add_apply,← exp_add]
    congr 1
    ring
  refine ⟨?_,fun z hz => ?_,fun z hz => ?_⟩
  · filter_upwards [h.nonneg,k.nonneg] with ω h₁ h₂
    exact add_nonneg h₁ h₂
  · rw [e]
    exact ((h.adapted _ hz).mono (ℱ.mono ht) le_rfl).mul (k.adapted _ hz)
  · rw [e]
    exact (h.law z hz).mul (k.law z hz) hs (h.adapted z hz)

lemma second (h : Exponential a P ℱ s t X V) (hb : ∀ᵐ ω ∂P, V ω ≤ K)
    {z : ℝ} (hz : 0 < z) :
    Integrable (fun ω => (tilt a z X V ω)^2) P ∧
    (∫ ω, (tilt a z X V ω)^2 ∂P) ≤ exp ((2*z)^a*K) := by
  have hy := h.law (2*z) (by positivity)
  have hi := hy.integrable.const_mul (exp ((2*z)^a*K))
  have he : ∀ᵐ ω ∂P, (tilt a z X V ω)^2 ≤ exp ((2*z)^a*K) * tilt a (2*z) X V ω := by
    filter_upwards [h.nonneg,hb] with ω h₁ h₂
    change 0 ≤ V ω at h₁
    unfold tilt
    rw [sq,← exp_add,← exp_add,exp_le_exp]
    linarith only [mul_nonneg (rpow_nonneg hz.le a) h₁,
      mul_le_mul_of_nonneg_left h₂ (rpow_nonneg (by positivity : 0 ≤ 2*z) a)]
  have hj : Integrable (fun ω => (tilt a z X V ω)^2) P := by
    apply hi.mono' ((h.law z hz).integrable.aestronglyMeasurable.pow 2)
    filter_upwards [he] with ω hw
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine ⟨hj,(integral_mono_ae hj hi he).trans_eq ?_⟩
  rw [integral_const_mul,hy.integral,mul_one]

theorem limit [ℱ.IsComplete P] {I Q : ℕ → Ω → ℝ}
    (h : ∀ n, Exponential a P ℱ s t (I n) (Q n)) (hb : ∀ n, ∀ᵐ ω ∂P, Q n ω ≤ K)
    (hi : ∀ᵐ ω ∂P, Tendsto (fun n => I n ω) atTop (𝓝 (X ω)))
    (hq : ∀ᵐ ω ∂P, Tendsto (fun n => Q n ω) atTop (𝓝 (V ω))) :
    Exponential a P ℱ s t X V := by
  have ht (z) : ∀ᵐ ω ∂P, Tendsto (fun n => tilt a z (I n) (Q n) ω) atTop
      (𝓝 (tilt a z X V ω)) := by
    filter_upwards [hi,hq] with ω h₁ h₂
    exact ((h₁.const_mul z).neg.sub (h₂.const_mul _)).rexp
  refine ⟨?_,fun z hz => measurable_lim (Y := fun n => tilt a z (I n) (Q n))
    (fun n => (h n).adapted z hz) (ht z),fun z hz => ?_⟩
  · filter_upwards [hq,ae_all_iff.mpr (fun n => (h n).nonneg)] with ω hw hn
    exact ge_of_tendsto' hw hn
  · exact UnitMean.of_limit (fun n => (h n).law z hz)
      (fun _ => (exp_pos _).le) (ht z) (fun n => (h n).second (hb n) hz)

end Exponential
end StableHeat.SPDE

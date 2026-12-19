import StableHeat.Poisson.Continuity

/-! An eventwise first-moment bound for compensated integrals, used
to prove (weakLp). The positive case uses the exponential martingale;
the signed case splits the marks into their two signs. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t r c v T L : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y Z V W : Ω → ℝ} {b : Prop} {A : Set Ω}

lemma Elementary.excess (h : Elementary N True t s F X V) (A : Set Ω) :
    (∫ w in A, |X w| ∂P) ≤ P.real A + 2*(∫ w, V w ∂P) := by
  have hi := h.centered.1
  have hv := h.action_integrable
  have he := h.exponential trivial
  have hx : (∫ w, X w ∂P) = 0 := by simpa using h.centered.2 _ MeasurableSet.univ
  let K := fun w => κ (X w+V w)
  have hk : Integrable K P := by
    simp only [K,κ,neg_add_rev,add_comm (-V _),← sub_eq_add_neg]
    exact (he.integrable.sub (integrable_const _)).add (hi.add hv)
  have heq : (∫ w, K w ∂P) = ∫ w, V w ∂P := by
    have e : K = density X V - (fun _ : Ω => (1:ℝ)) + (X+V) := by
      ext w
      simp only [K,κ,Pi.add_apply,Pi.neg_apply,density,neg_add,sub_eq_add_neg]
    rw [e,integral_add' (he.integrable.sub (integrable_const _)) (hi.add hv),
      integral_sub' he.integrable (integrable_const _),integral_add' hi hv,he.integral,hx,
      integral_const,probReal_univ,one_smul]; ring
  have hm (w) : |X w| ≤ 1 + (K w + V w) := by
    apply abs_le.mpr
    constructor
    · have hb := neg_bound (X w + V w) 1 zero_lt_one
      rw [inv_one,one_mul] at hb
      unfold K
      linarith only [hb]
    · unfold K κ
      linarith only [exp_pos (-(X w+V w)),h.nn w]
  have hu := (hk.add hv).integrableOn (s := A)
  refine (integral_mono hi.abs.integrableOn
    ((integrable_const (1:ℝ)).add hu) hm).trans ?_
  have hn : (0 : Ω → ℝ) ≤ᵐ[P] K + V :=
    ae_of_all _ fun w => add_nonneg (κ_nn _) (h.nn w)
  rw [integral_add' (integrable_const _) hu,setIntegral_const,smul_eq_mul,mul_one]
  refine add_le_add le_rfl ((setIntegral_le_integral (hk.add hv) hn).trans_eq ?_)
  rw [integral_add' hk hv,heq,two_mul]

lemma Elementary.event_bound (h : Elementary N b t s F X V) (A : Set Ω) :
    (∫ w in A, |X w| ∂P) ≤ 2*P.real A + 2*(∫ w, V w ∂P) := by
  obtain ⟨G,H,Y,Z,U,W,h₁,h₂,h₃,h₄⟩ := h.parts
  have hi := h₁.centered.1.abs.integrableOn (s := A)
  have hj := h₂.centered.1.abs.integrableOn (s := A)
  refine (integral_mono_ae h.centered.1.abs.integrableOn (hi.add hj) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae h₃] with w hw
    rw [hw]; exact abs_sub _ _
  rw [integral_add' hi hj,show V = U + W from (funext h₄).symm,
    integral_add' h₁.action_integrable h₂.action_integrable]
  linarith only [h₁.excess A,h₂.excess A]

theorem IsIntegral.event_bound (h : IsIntegral N b s t F X) (A : Set Ω) :
    (∫ w in A, |X w| ∂P) ≤ 2*P.real A + 2*(∫ w, action (intensity a) (F w) ∂P) := by
  obtain ⟨h⟩ := h
  obtain ⟨B,hB,hb⟩ := h.dom
  have hx : Tendsto (fun n => ∫ w in A, |h.Y n w| ∂P) atTop (𝓝 (∫ w in A, |X w| ∂P)) := by
    refine tendsto_integral_of_dominated_convergence B
      (fun n => (h.simple n).centered.1.abs.aestronglyMeasurable.restrict) hB.integrableOn ?_
      (ae_restrict_of_ae (h.limit.mono fun _ e => e.abs))
    intro n
    simpa only [Real.norm_eq_abs,abs_abs] using ae_restrict_of_ae (s := A) (hb n)
  exact le_of_tendsto_of_tendsto' hx (tendsto_const_nhds.add
    (tendsto_const_nhds.mul h.action_converges)) fun n => (h.simple n).event_bound A

end StableHeat.Poisson

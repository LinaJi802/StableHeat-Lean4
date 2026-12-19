import StableHeat.Poisson.Sign

/-! Continuity of the ordinary predictable integral for the modular
κ(|x|). In particular the graph closure is single valued. -/
noncomputable section
namespace StableHeat.Poisson
open Set MeasureTheory Filter Real Topology
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {a s t : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y V : Ω → ℝ} {b c : Prop}

lemma Elementary.neg (h : Elementary N b t s F X V) :
    Elementary N False t s (fun ω p => -F ω p) (fun ω => -X ω) V := by
  induction h with
  | zero s => simpa using (zero (N := N) (positive := False) (t := t) s)
  | branch B hB _ _ ih ik =>
    convert branch B hB ih ik using 1
    · ext ω p; by_cases hw : ω ∈ B <;> simp [hw]
    · ext ω; by_cases hw : ω ∈ B <;> simp [hw]
  | cons hs hr ht hf _ _ ih =>
    have hx := cons hs hr ht (hf.mul (-1)) (fun hb => hb.elim) ih
    simp only [Noise.step_scale] at hx
    simpa only [action,neg_one_mul,abs_neg,neg_add] using hx

lemma IsIntegral.neg (h : IsIntegral N b s t F X) :
    IsIntegral N False s t (fun ω p => -F ω p) (fun ω => -X ω) := by
  obtain ⟨h⟩ := h
  refine ⟨⟨_,_,_,fun n => (h.simple n).neg,?_,?_,?_,?_⟩⟩
  · exact h.fieldLimit.mono fun _ e => e.neg
  · simpa only [abs_neg] using h.fieldDom
  · exact h.limit.mono fun _ e => e.neg
  · simpa only [norm_neg] using h.dom

variable [IsProbabilityMeasure P]

lemma Elementary.L1 (h : Elementary N b t s F X V) {ε : ℝ} (hε : 0 < ε) :
    (∫ ω, |X ω| ∂P) ≤ 4*ε + 2*(1+ε⁻¹)*(∫ ω, V ω ∂P) := by
  obtain ⟨G,H,Y,Z,U,W,h₁,h₂,h₃,h₄⟩ := h.parts
  have hi := h₁.centered.1.abs
  have hj := h₂.centered.1.abs
  refine (integral_mono_ae h.centered.1.abs (hi.add hj) ?_).trans ?_
  · filter_upwards [h₃] with ω he
    rw [he]; exact abs_sub _ _
  · rw [integral_add' hi hj,show V = U + W from (funext h₄).symm,
      integral_add' h₁.action_integrable h₂.action_integrable]
    linarith only [h₁.L1_positive hε,h₂.L1_positive hε]

theorem Approx.action_converges (h : Approx N b s t F X) :
    Tendsto (fun n => ∫ ω, h.V n ω ∂P) atTop
      (𝓝 (∫ ω, action (intensity a) (F ω) ∂P)) := by
  obtain ⟨B,hB,hb⟩ := h.fieldDom
  apply tendsto_integral_of_dominated_convergence _ (fun n =>
    (h.simple n).measurable.aestronglyMeasurable) hB.integral_prod_left ?_ h.cost_limit
  intro n
  filter_upwards [hB.prod_right_ae,Measure.ae_ae_of_ae_prod (hb n)] with ω hi he
  rw [Real.norm_eq_abs,abs_of_nonneg ((h.simple n).nn _),← ((h.simple n).properties ω).2.2.2]
  exact integral_mono_ae ((h.simple n).properties ω).2.2.1 hi he

theorem IsIntegral.L1 (h : IsIntegral N b s t F X) {ε : ℝ} (hε : 0 < ε) :
    (∫ ω, |X ω| ∂P) ≤ 4*ε + 2*(1+ε⁻¹)*(∫ ω, action (intensity a) (F ω) ∂P) := by
  obtain ⟨h⟩ := h
  obtain ⟨B,hB,hb⟩ := h.dom
  have hx : Tendsto (fun n => ∫ ω, |h.Y n ω| ∂P) atTop (𝓝 (∫ ω, |X ω| ∂P)) := by
    refine tendsto_integral_of_dominated_convergence B (fun n =>
      (h.simple n).centered.1.abs.aestronglyMeasurable) hB ?_ (h.limit.mono fun _ e => e.abs)
    simpa only [Real.norm_eq_abs,abs_abs] using hb
  exact le_of_tendsto_of_tendsto' hx (tendsto_const_nhds.add
    (tendsto_const_nhds.mul h.action_converges)) fun n => (h.simple n).L1 hε

theorem IsIntegral.unique (h : IsIntegral N b s t F X) (k : IsIntegral N c s t G Y)
    (he : ∀ᵐ p ∂P.prod (intensity a), F p.1 p.2 = G p.1 p.2) :
    X =ᵐ[P] Y := by
  have hh := (h.weaken (fun h : False => h.elim)).add k.neg
  have e : (∫ ω, action (intensity a) (fun p => F ω p + -G ω p) ∂P) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.ae_ae_of_ae_prod he] with ω hw
    apply integral_eq_zero_of_ae
    filter_upwards [hw] with p hp
    change F ω p = G ω p at hp
    simp [hp]
  have ht : Tendsto (fun ε : ℝ => 4*ε) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hu.const_mul 4
  have hz : (∫ ω, |X ω + -Y ω| ∂P) = 0 := by
    refine le_antisymm (ge_of_tendsto ht ?_) (integral_nonneg fun _ => abs_nonneg _)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa only [e,mul_zero,add_zero] using hh.L1 (show 0 < ε from hε)
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
    hh.centered.1.abs).mp hz
  filter_upwards [ha] with ω hw
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hw)

end StableHeat.Poisson

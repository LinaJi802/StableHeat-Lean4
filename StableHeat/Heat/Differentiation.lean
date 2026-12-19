import StableHeat.Heat.Shape

/-! Differentiating the heat average at fixed terminal time. -/
noncomputable section
namespace StableHeat.Heat.Shape
open Real Set MeasureTheory Topology Filter
open Form (m)
variable {f : ℝ → ℝ} (S : Shape f) {r t : ℝ}

lemma dominator (hr : 0 < r) (hrt : r < t) (x : ℝ) :
    ∃ B : ℝ → ℝ, Integrable B m ∧ ∀ y, ∀ s ∈ Icc (r/2) ((r+t)/2),
      ‖S.integrand t x s y‖ ≤ B y := by
  let l := r/2
  let u := (r+t)/2
  have hl : 0 < l := by unfold l; linarith
  have hu : u < t := by unfold u; linarith
  obtain ⟨C,hC,hc⟩ := S.bound
  let A := 1 / (2*l)
  let D := 1 / (2*√l*√(t-u))
  refine ⟨fun y => A*C + D*(|y| * C), (integrable_const _).add
    ((gaussian_id.abs.mul_const C).const_mul D),fun y s hs => ?_⟩
  have h₁ : l ≤ s := hs.1
  have h₂ : s ≤ u := hs.2
  have hp := hl.trans_le h₁
  have hlt := h₂.trans_lt hu
  have h₃ : 1/(2*s) ≤ A := by unfold A; gcongr
  have h₄ : 1/(2*√s*√(t-s)) ≤ D := by unfold D; gcongr
  have hp' := sub_pos.mpr hlt
  rw [Real.norm_eq_abs,integrand]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 1/(2*s)),
    abs_mul (1/(2*√s*√(t-s))),abs_of_nonneg (by positivity : 0 ≤ 1/(2*√s*√(t-s))),abs_mul y]
  refine add_le_add (mul_le_mul h₃ (hc _).2.2.2 (abs_nonneg _) (by unfold A; positivity))
    (mul_le_mul h₄ (mul_le_mul_of_nonneg_left (hc _).2.1 (abs_nonneg _)) (by positivity) ?_)
  exact (show 0 ≤ 1/(2*√s*√(t-s)) by positivity).trans h₄

include S in
lemma continuity (hr : 0 < r) (t x) : ContinuousAt (back (dilate f) t x) r := by
  obtain ⟨C,_,hc⟩ := S.bound
  change ContinuousAt (fun s => ∫ y, f (z t x s y) ∂m) r
  apply continuousAt_of_dominated (bound := fun _ => C)
  · exact .of_forall fun s => (S.cf.comp (cz t x s)).aestronglyMeasurable
  · exact .of_forall fun s => .of_forall fun y => by rw [Real.norm_eq_abs]; exact (hc _).1
  · exact integrable_const _
  · refine .of_forall fun y => S.cf.continuousAt.comp
      (f := fun s => z t x s y) ?_
    unfold z
    exact (continuousAt_const.add
      ((continuousAt_const.sub (continuousAt_id' r)).sqrt.mul continuousAt_const)).div
      (continuousAt_id' r).sqrt (sqrt_pos_of_pos hr).ne'

lemma backward_derivative (hr : 0 < r) (hrt : r < t) (x) :
    HasDerivAt (back (dilate f) t x) (back S.src t x r) r := by
  obtain ⟨B,hB,hb⟩ := S.dominator hr hrt x
  have hn : Icc (r/2) ((r+t)/2) ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  rw [← S.expectation hr hrt x]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := m)
    (F := fun s y => f (z t x s y)) (F' := S.integrand t x)
    hn (.of_forall fun s => (S.cf.comp (cz t x s)).aestronglyMeasurable) ?_ ?_
    (.of_forall hb) hB ?_).2
  · exact (S.strip.bb r hr).integral (t-r) x
  · have hd := S.cd
    have hz := cz t x r
    apply Continuous.aestronglyMeasurable
    unfold integrand
    fun_prop
  · exact .of_forall fun y s hs =>
      S.time_d (by linarith [hs.1]) (by linarith [hs.2]) x y

theorem trajectory : Trajectory (dilate f) S.src := by
  refine ⟨S.strip,S.src_strip.bb,?_,?_⟩
  · intro s t hs hst x
    obtain ⟨C,_,hc⟩ := S.src_strip.bound s t hs hst
    exact ac_of_bounded_derivative (g := back S.src t x) hst (fun _ hr =>
      (S.continuity (hs.trans_le hr.1) t x).continuousWithinAt)
      (fun _ hr => S.backward_derivative (hs.trans hr.1) hr.2 x)
      (fun _ hr => P_bound (hc _ (Ioo_subset_Icc_self hr)) _ _)
  · intro s t hs _ x
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun _ hr =>
      S.backward_derivative (hs.trans hr.1) hr.2 _

theorem similarity {b d : ℝ → ℝ} (h : Amplitude b d) :
    Trajectory (fun r x => b r * f (x/√r)) (fun r x =>
      d r * f (x/√r) + b r * (-(1/(2*r)) * ((x/√r)*S.D (x/√r) + S.L (x/√r)))) :=
  S.trajectory.multiply h

end StableHeat.Heat.Shape

import RevisedConsistency
import checks.AverageMonotone
import checks.ComparisonAtZero
import checks.LaplaceDirection
import checks.Quotient
import StableHeat.Existence
import StableHeat.Secant.Slopes

/-!
Weighted first moment (2.4a) for bounded nonnegative Borel data.
The law started at a point gives convergence of the deterministic
difference quotients. The mild equation and the conditional identity
are then obtained by two separate dominated convergence arguments.
-/
noncomputable section
namespace Manuscript.Weighted1222
open Real Set Filter Topology MeasureTheory ProbabilityTheory StableHeat Heat SPDE
open scoped NNReal ENNReal
variable {a s t ε : ℝ} {f g : ℝ → ℝ}

def Z (a : ℝ) (f g : ℝ → ℝ) (t x : ℝ) :=
  limUnder atTop fun n => quotient a (mesh n) f g t x

private lemma recover {z : ℕ → ℝ} {B l : ℝ} (hb : ∀ n, z n ∈ Icc 0 B)
    (hl : Tendsto (fun n => Details.incrementExp (mesh n) (z n)) atTop (𝓝 l)) :
    Tendsto z atTop (𝓝 l) := by
  have he := ((mesh_limit.mono_right nhdsWithin_le_nhds).mul_const B).neg.rexp
  rw [zero_mul,neg_zero,exp_zero] at he
  have hu := hl.div he one_ne_zero
  rw [div_one] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun n => (Details.increment_range (mesh_pos n) (hb n).1).2) (fun n => ?_)
  apply (le_div_iff₀ (exp_pos _)).mpr
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (hb n).2 (mesh_pos n).le))) (hb n).1).trans
    (Details.increment_range (mesh_pos n) (hb n).1).1

lemma Z_limit (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g) (t x : ℝ) :
    Tendsto (fun n => quotient a (mesh n) f g t x) atTop (𝓝 (Z a f g t x)) := by
  rcases le_total t 0 with ht | ht
  · have hh : Tendsto (fun n => quotient a (mesh n) f g t x) atTop (𝓝 (g x)) := by
      refine tendsto_const_nhds.congr' (.of_forall fun n => ?_)
      dsimp only [quotient]
      rw [functionV_nonpos ht,functionV_nonpos ht,perturbed,
        add_sub_cancel_left,mul_div_cancel_left₀ _ (mesh_pos n).ne']
    rwa [Z,hh.limUnder_eq]
  obtain ⟨_,X,u,H,_⟩ := Joint.existence ha (Cut.atom x)
  let A := exp (-(functionV a f t x))
  let B := ∫ w, exp (-eval (X t w) f) * eval (X t w) g ∂Joint.Q a
  have h : Tendsto (fun n =>
      A * Details.incrementExp (mesh n) (quotient a (mesh n) f g t x)) atTop (𝓝 B) := by
    have hh := Details.avg_limit (H.eval_integrable ht hf) (H.eval_integrable ht hg)
      (fun _ => eval_nn _ hf.nn) (fun _ => eval_nn _ hg.nn)
    refine hh.congr' (.of_forall fun n => ?_)
    have hq := H.laplace_quotient ha hf hg (mesh_pos n) ht
    simpa only [Cut.eval_atom] using! hq.1.trans hq.2.1
  have hA : A ≠ 0 := (exp_pos _).ne'
  have hz : Tendsto (fun n => quotient a (mesh n) f g t x) atTop (𝓝 (B/A)) := by
    apply recover (z := fun n => quotient a (mesh n) f g t x) (B := Heat.P t g x)
      (fun n => quotient_bounds ha hf hg (mesh_pos n) t x)
    simpa only [mul_div_cancel_left₀ _ hA] using h.div_const A
  rwa [Z,hz.limUnder_eq]

theorem Z_bounds (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g) (t x : ℝ) :
    0 ≤ Z a f g t x ∧ Z a f g t x ≤ Heat.P t g x :=
  isClosed_Icc.mem_of_tendsto (Z_limit ha hf hg t x)
    (.of_forall fun n => quotient_bounds ha hf hg (mesh_pos n) t x)

private lemma quotient_meas (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (he : 0 < ε) : Measurable (Function.uncurry (quotient a ε f g)) :=
  (((hf.add (hg.scale he.le)).mild ha).meas.sub (hf.mild ha).meas).div_const _

theorem Z_meas (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g) :
    Measurable (Function.uncurry (Z a f g)) :=
  measurable_of_tendsto_metrizable (f := fun n => Function.uncurry (quotient a (mesh n) f g))
    (fun n => quotient_meas ha hf hg (mesh_pos n))
    (tendsto_pi_nhds.mpr fun p => Z_limit ha hf hg p.1 p.2)

lemma Z_data (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g) (t : ℝ) :
    Data (Z a f g t) := by
  obtain ⟨B,hb⟩ := (hg.propagate t).bound
  have hn := fun x => (Z_bounds ha hf hg t x).1
  exact ⟨BB.of_nonneg (slice (Z_meas ha hf hg) t) hn (C := B)
    (fun x => (Z_bounds ha hf hg t x).2.trans ((le_abs_self _).trans (hb x))),hn⟩

theorem Z_initial (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g) :
    Z a f g 0 = g := by
  funext x
  refine tendsto_nhds_unique (Z_limit ha hf hg 0 x)
    (tendsto_const_nhds.congr' (.of_forall fun n => ?_))
  dsimp only [quotient]
  rw [functionV_nonpos le_rfl,functionV_nonpos le_rfl,perturbed,
    add_sub_cancel_left,mul_div_cancel_left₀ _ (mesh_pos n).ne']

private def source (a ε : ℝ) (f g : ℝ → ℝ) (r y : ℝ) :=
  ε⁻¹ * (reaction a (functionV a (perturbed f g ε)) r y - reaction a (functionV a f) r y)

private lemma source_eq (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (he : 0 < ε) (t x : ℝ) :
    source a ε f g t x = -(Mix.slope a (functionV a f t x)
      (functionV a (perturbed f g ε) t x) * quotient a ε f g t x) := by
  have hk : Data (perturbed f g ε) := hf.add (hg.scale he.le)
  have ho := hf.ordered hk ha (perturbed_order hg he f) t x
  unfold source reaction quotient
  rw [← mul_div_assoc,Mix.slope_id ha ((hf.sol ha t).nn x) ho]
  ring

private lemma finite_mild (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (he : 0 < ε) : Evolves (datum g) (source a ε f g) (quotient a ε f g) := by
  have hk : Data (perturbed f g ε) := hf.add (hg.scale he.le)
  have hK := Free.of_function hk.toBB hk.nn
  have hF := Free.of_function hf.toBB hf.nn
  obtain ⟨c,h₁,h₂⟩ := common_cap ha hK hF
  have hU := h₁.negative (hk.mild ha).within
  have hV := h₂.negative (hf.mild ha).within
  intro t ht x
  have hj : J (source a ε f g) t x = ε⁻¹ *
      (J (reaction a (functionV a (perturbed f g ε))) t x -
       J (reaction a (functionV a f)) t x) := by
    unfold J
    rw [← integral_sub (hU.back_integrable hK (k_rate h₁.pos) ht x)
      (hV.back_integrable hF (k_rate h₂.pos) ht x),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [back]
    unfold source
    rw [P_scale,P_sub (hU.bb hK hr.1) (hV.bb hF hr.1)]
    rfl
  rw [hj,quotient,(hk.mild ha).eqn t ht x,(hf.mild ha).eqn t ht x]
  unfold datum perturbed
  rw [P_add hf.toBB (hg.toBB.scale _),P_scale]
  field_simp
  ring

private lemma source_limit (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g) (t x : ℝ) :
    Tendsto (fun n => source a (mesh n) f g t x) atTop
      (𝓝 (-(a * functionV a f t x ^ (a-1) * Z a f g t x))) := by
  let v := functionV a f t x
  let w := fun n => functionV a (perturbed f g (mesh n)) t x
  have hz := Z_limit ha hf hg t x
  have hw : Tendsto w atTop (𝓝 v) := by
    have h := (hz.mul (mesh_limit.mono_right nhdsWithin_le_nhds)).add_const v
    simpa only [quotient,div_mul_cancel₀ _ (mesh_pos _).ne',mul_zero,zero_add,
      v,sub_add_cancel] using h
  have hs (n) := Mix.slope_bounds ha ((hf.sol ha t).nn x)
    (hf.ordered (hf.add (hg.scale (mesh_pos n).le)) ha (perturbed_order hg (mesh_pos n) f) t x)
  have hsl : Tendsto (fun n => Mix.slope a v (w n)) atTop (𝓝 (a*v^(a-1))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hw.rpow_const (.inr (sub_nonneg.mpr ha.1.le))).const_mul a)
      (fun n => (hs n).1) (fun n => (hs n).2)
  exact (hsl.mul hz).neg.congr' (.of_forall fun n => (source_eq ha hf hg (mesh_pos n) t x).symm)

theorem Z_mild (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (ht : 0 < t) (x : ℝ) :
    Z a f g t x = Heat.P t g x - ∫ r in Ioc 0 t,
      Heat.P (t-r) (fun y => a * functionV a f r y ^ (a-1) * Z a f g r y) x := by
  have hm := hf.add hg
  obtain ⟨c,hc⟩ := exists_cap ha (Free.of_function hm.toBB hm.nn)
  have hu (n) : Control (source a (mesh n) f g) (datum g) (k c) := by
    have he := mesh_pos n
    have hk : Data (perturbed f g (mesh n)) := hf.add (hg.scale he.le)
    refine ⟨measurable_const.mul (((hk.mild ha).meas.pow_const a).neg.sub
      ((hf.mild ha).meas.pow_const a).neg),?_⟩
    intro r hr y
    have h1 : mesh n ≤ 1 := (div_le_self zero_le_one (by simp) : 1/((n:ℝ)+1) ≤ 1)
    have ho := hk.ordered hm ha (fun z => add_le_add le_rfl
      (mul_le_of_le_one_left (hg.nn z) h1)) r y
    have h2 := Mix.slope_bounds ha ((hf.sol ha r).nn y)
      (hf.ordered hk ha (perturbed_order hg he f) r y)
    have hn := (mul_nonneg (zero_lt_one.trans ha.1).le
      (rpow_nonneg ((hf.sol ha r).nn y) (a-1))).trans h2.1
    have hs := h2.2.trans ((mul_le_mul_of_nonneg_left
      (rpow_le_rpow ((hk.sol ha r).nn y) ho (sub_nonneg.mpr ha.1.le))
      (zero_lt_one.trans ha.1).le).trans (hc.rate (hm.mild ha).within hr y))
    have hq := quotient_bounds ha hf hg he r y
    rw [source_eq ha hf hg he,abs_neg,abs_of_nonneg (mul_nonneg hn hq.1)]
    exact mul_le_mul hs hq.2 hq.1 (hn.trans hs)
  have hj := J_tendsto (f := fun n => source a (mesh n) f g)
    (G := fun r y => -(a * functionV a f r y ^ (a-1) * Z a f g r y))
    (Free.of_function hg.toBB hg.nn) (k_rate hc.pos) hu
    (fun r _ y => source_limit ha hf hg r y) ht x
  have hh := tendsto_nhds_unique (Z_limit ha hf hg t x)
    ((hj.const_add (Heat.P t g x)).congr' (.of_forall fun n =>
      (finite_mild ha hf hg (mesh_pos n) t ht x).symm))
  simpa only [J,back,Heat.P,integral_neg,sub_eq_add_neg] using hh

/-- The linearized equation. The upper bound by the free heat flow
is a consequence of this definition. -/
structure IsMild (a : ℝ) (f g : ℝ → ℝ) (W : SpaceTime) : Prop where
  meas : Measurable (Function.uncurry W)
  nn : ∀ r > 0, ∀ y, 0 ≤ W r y
  initial : W 0 = g
  eqn : ∀ t > 0, ∀ x, W t x = Heat.P t g x - ∫ r in Ioc 0 t,
    Heat.P (t-r) (fun y => a * functionV a f r y ^ (a-1) * W r y) x

theorem Z_solution (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g) :
    IsMild a f g (Z a f g) :=
  ⟨Z_meas ha hf hg,fun r _ x => (Z_bounds ha hf hg r x).1,
    Z_initial ha hf hg,fun _ ht => Z_mild ha hf hg ht⟩

private lemma from_zero {W : SpaceTime} (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (hw : IsMild a f g W) :
    Mix.FromZero (datum g) (fun r y => a * functionV a f r y ^ (a-1)) W := by
  have hQ := Free.of_function hg.toBB hg.nn
  obtain ⟨c,hc⟩ := exists_cap ha (Free.of_function hf.toBB hf.nn)
  have hn (r y) : 0 ≤ a * functionV a f r y ^ (a-1) :=
    mul_nonneg (zero_lt_one.trans ha.1).le (rpow_nonneg ((hf.sol ha r).nn y) _)
  refine ⟨hQ,⟨hw.meas,hw.nn,?_⟩,
    ⟨c,hQ,hc.pos,measurable_const.mul ((hf.mild ha).meas.pow_const (a-1)),
      fun r _ y => hn r y,fun _ hr y => hc.rate (hf.mild ha).within hr y⟩,?_⟩
  · intro t ht x
    rw [hw.eqn t ht,datum]
    apply sub_le_self
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact P_nonneg (fun y => mul_nonneg (hn r y) (hw.nn r hr.1 y)) _ _
  intro t ht x
  simpa only [datum,J,back,Mix.insertPotential,Heat.P,integral_neg,sub_eq_add_neg]
    using hw.eqn t ht x

theorem Z_unique {W : SpaceTime} (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (hw : IsMild a f g W) (ht : 0 ≤ t) : W t = Z a f g t := by
  rcases ht.eq_or_lt with e | h
  · rw [← e,hw.initial,Z_initial ha hf hg]
  exact funext ((from_zero ha hf hg hw).unique (from_zero ha hf hg (Z_solution ha hf hg)) h)

section Conditional
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : SPDE.State} {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X : SPDE.Path Ω} {u : SPDE.Density Ω}

private lemma weighted_set (hx : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Data f) (hg : Data g) (hs : 0 ≤ s) (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (∫ w in A, Details.mixed f g (X t w) ∂P) =
      ∫ w in A, Details.mixed (functionV a f (t-s)) (Z a f g (t-s)) (X s w) ∂P := by
  let r := t-s
  let v := functionV a f r
  let p := fun n => perturbed f g (mesh n)
  let b := fun n => functionV a (p n) r
  let d := fun n => quotient a (mesh n) f g r
  have hv : Data v := hf.sol ha r
  have hp (n) : Data (p n) := hf.add (hg.scale (mesh_pos n).le)
  have hb (n) : Data (b n) := (hp n).sol ha r
  have hP := hg.propagate r
  obtain ⟨C,hC⟩ := hP.bound
  have hd (n x) : d n x ∈ Icc 0 (Heat.P r g x) := quotient_bounds ha hf hg (mesh_pos n) r x
  have hD (n) : Data (d n) :=
    ⟨BB.of_nonneg (slice (quotient_meas ha hf hg (mesh_pos n)) r) (fun x => (hd n x).1)
      (C := C) (fun x => (hd n x).2.trans ((le_abs_self _).trans (hC x))),fun x => (hd n x).1⟩
  have he (n) : b n = fun y => v y + mesh n * d n y := by
    funext y
    dsimp only [b,v,d,p,quotient]
    rw [mul_div_cancel₀ _ (mesh_pos n).ne',add_sub_cancel]
  have hl (ν : SPDE.State) :
      Tendsto (fun n => (transform v ν - transform (b n) ν)/mesh n)
        atTop (𝓝 (Details.mixed v (Z a f g r) ν)) := by
    have h1 (n x) : |mesh n*d n x| ≤ mesh n*C := by
      rw [abs_mul,abs_of_pos (mesh_pos n),abs_of_nonneg (hd n x).1]
      exact mul_le_mul_of_nonneg_left ((hd n x).2.trans ((le_abs_self _).trans (hC x)))
        (mesh_pos n).le
    have h2 (x) : Tendsto (fun n => mesh n*d n x / mesh n) atTop (𝓝 (Z a f g r x)) :=
      (Z_limit ha hf hg r x).congr' (.of_forall fun n =>
        (mul_div_cancel_left₀ (d n x) (mesh_pos n).ne').symm)
    have hh := first_limit ν mesh_pos (mesh_limit.mono_right nhdsWithin_le_nhds)
      (fun n => (hD n).scale (mesh_pos n).le) h1 h2
    refine (hh.const_mul (transform v ν)).congr' (.of_forall fun n => ?_)
    dsimp only
    rw [he,transform_add hv ((hD n).scale (mesh_pos n).le)]
    ring
  have hi := (hx.transform_integrable hs hv.meas hv.nn).integrableOn (s := A)
  have hj (n) := (hx.transform_integrable hs (hb n).meas (hb n).nn).integrableOn (s := A)
  have hw (n : ℕ) (ν : SPDE.State) :
      ‖(transform v ν - transform (b n) ν)/mesh n‖ ≤ eval ν (Heat.P r g) := by
    rw [he]
    exact (Details.transform_slope_bound hv (hD n) (mesh_pos n) ν).trans
      (integral_mono (hD n).integrable hP.integrable (fun x => (hd n x).2))
  have h := tendsto_integral_of_dominated_convergence
    (F := fun n w => (transform v (X s w) - transform (b n) (X s w))/mesh n)
    (f := fun w => Details.mixed v (Z a f g r) (X s w))
    (fun w => eval (X s w) (Heat.P r g))
    (fun n => ((hi.sub (hj n)).div_const _).aestronglyMeasurable)
    (hx.eval_integrable hs hP).integrableOn
    (fun n => ae_of_all _ fun _ => hw n _) (ae_of_all _ fun _ => hl _)
  refine tendsto_nhds_unique (Details.transform_direction hx (hs.trans hst) hf hg A)
    (h.congr' (.of_forall fun n => ?_))
  dsimp only
  rw [integral_div,integral_sub hi (hj n),hx.laplace_set ha hf hs hst hA]
  exact congrArg (fun z => ((∫ w in A, transform v (X s w) ∂P) - z)/mesh n)
    (hx.laplace_set ha (hp n) hs hst hA).symm

theorem weighted_conditional (hx : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Data f) (hg : Data g) (hs : 0 ≤ s) (hst : s ≤ t) :
    P[(fun w => Details.mixed f g (X t w)) | ℱ s] =ᵐ[P]
      (fun w => Details.mixed (functionV a f (t-s)) (Z a f g (t-s)) (X s w)) := by
  have hv := hf.sol ha (t-s)
  have hz := Z_data ha hf hg (t-s)
  have hm := (Details.mixed_meas hv hz).comp (hx.adapted _ hs)
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _)
    (Details.mixed_integrable hx (hs.trans hst) hf hg)
    (fun _ _ _ => (Details.mixed_integrable hx hs hv hz).integrableOn)
    (fun _ hA _ => (weighted_set hx ha hf hg hs hst hA).symm)
    hm.aestronglyMeasurable).symm

end Conditional

/-- Formula (2.4a) for the revised weak solution with its original filtration. -/
theorem weighted_first_moment {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {X : Manuscript.Path Ω} {u : Manuscript.Density Ω} {μ : Manuscript.State}
    {N : Ω → Measure Manuscript.Mark} {s t : ℝ≥0}
    (hn : IsNoise a P 𝓕 N) (ha : a ∈ Ioo (1:ℝ) 2)
    (hx : Revision.Weak a P 𝓕 N μ X u)
    (hf : Data f) (hg : Data g) (hst : s ≤ t) :
    P[(fun w => exp (-eval (X t w) f) * eval (X t w) g) | 𝓕 s] =ᵐ[P]
      (fun w => exp (-eval (X s w) (functionV a f ((t:ℝ)-s))) *
        eval (X s w) (Z a f g ((t:ℝ)-s))) := by
  have H := (dynamics_iff hn ha).mp ((Revision.weak_iff hn ha).mp hx)
  have he : HalfLine.extendTime 𝓕 s = 𝓕 s := by rw [HalfLine.extend_apply,Real.toNNReal_coe]
  simpa only [Details.mixed,transform,Real.toNNReal_coe,he] using
    weighted_conditional H ha hf hg s.coe_nonneg (show (s:ℝ) ≤ t from hst)

/-- Both assertions of (2.4a) for any nonnegative Borel mild solution. -/
theorem formula_2_4a {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {X : Manuscript.Path Ω} {u : Manuscript.Density Ω} {μ : Manuscript.State}
    {N : Ω → Measure Manuscript.Mark} {s t : ℝ≥0} {W : SpaceTime}
    (hn : IsNoise a P 𝓕 N) (ha : a ∈ Ioo (1:ℝ) 2)
    (hx : Revision.Weak a P 𝓕 N μ X u)
    (hf : Data f) (hg : Data g) (hw : IsMild a f g W) (hst : s ≤ t) :
    (P[(fun w => exp (-eval (X t w) f) * eval (X t w) g) | 𝓕 s] =ᵐ[P]
      (fun w => exp (-eval (X s w) (functionV a f ((t:ℝ)-s))) *
        eval (X s w) (W ((t:ℝ)-s)))) ∧
    ∀ r ≥ 0, ∀ y, 0 ≤ W r y ∧ W r y ≤ Heat.P r g y := by
  constructor
  · rw [Z_unique ha hf hg hw (sub_nonneg.mpr (show (s:ℝ) ≤ t from hst))]
    exact weighted_first_moment hn ha hx hf hg hst
  intro r hr y
  rw [Z_unique ha hf hg hw hr]
  exact Z_bounds ha hf hg r y

end Manuscript.Weighted1222

#print axioms Manuscript.Weighted1222.Z_meas
#print axioms Manuscript.Weighted1222.Z_initial
#print axioms Manuscript.Weighted1222.Z_bounds
#print axioms Manuscript.Weighted1222.Z_mild
#print axioms Manuscript.Weighted1222.Z_solution
#print axioms Manuscript.Weighted1222.Z_unique
#print axioms Manuscript.Weighted1222.weighted_first_moment
#print axioms Manuscript.Weighted1222.formula_2_4a

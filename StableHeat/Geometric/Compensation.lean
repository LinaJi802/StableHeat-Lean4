import StableHeat.Geometric.Gap
import StableHeat.Jet.Identity

/-! The integrated loss estimate for two nonnegative tests with
nonpositive local generator. -/
noncomputable section
namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory
variable {ι Ω W Z : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Z]
  {F G : Jet.Test ι} {x b : Jet.Vec ι} {j : Z → Jet.Vec ι} {ν : Measure Z}

structure Super (ν : Measure Z) (F : Jet.Test ι) (x b : Jet.Vec ι) (j : Z → Jet.Vec ι) : Prop where
  int : Integrable (fun z => F.rem x (j z)) ν
  le : F.dir x b + (∫ z, F.rem x (j z) ∂ν) ≤ 0

lemma local_bound (hf : Super ν F x b j) (hg : Super ν G x b j)
    (hF : 0 < F.val x) (hG : 0 < G.val x)
    (hp : ∀ᵐ z ∂ν, 0 ≤ F.val (x+j z) ∧ 0 ≤ G.val (x+j z))
    (hi : Integrable (fun z => (geom F G).rem x (j z)) ν) :
    Integrable (fun z => loss F G x (j z)) ν ∧
      (∫ z, loss F G x (j z) ∂ν) ≤
        -((geom F G).dir x b + ∫ z, (geom F G).rem x (j z) ∂ν) := by
  let L₁ := slope (F.val x) (G.val x)
  let L₂ := slope (G.val x) (F.val x)
  have he : (fun z => loss F G x (j z)) =ᵐ[ν]
      fun z => L₁*F.rem x (j z) + L₂*G.rem x (j z) - (geom F G).rem x (j z) :=
    hp.mono fun _ hw => geom_rem hF hG hw.1 hw.2
  have hu := hf.int.const_mul L₁
  have hv := hg.int.const_mul L₂
  refine ⟨((hu.add hv).sub hi).congr he.symm,?_⟩
  have hk : Integrable (fun z => L₁*F.rem x (j z) + L₂*G.rem x (j z)) ν := hu.add hv
  rw [integral_congr_ae he,integral_sub hk hi,integral_add hu hv,integral_const_mul,
    integral_const_mul,geom_dir]
  unfold L₁ L₂
  linarith only [mul_nonpos_of_nonneg_of_nonpos (slope_nn (F.val x) (G.val x)) hf.le,
    mul_nonpos_of_nonneg_of_nonpos (slope_nn (G.val x) (F.val x)) hg.le]

variable {S : Jet.Sample ι Ω W (W × Z)} [SFinite ν]

def charge (S : Jet.Sample ι Ω W (W × Z)) (F G : Jet.Test ι) (p : W × Z) :=
  loss F G (S.pre p) (S.jump p)

theorem compensation [SFinite S.time] (ht : S.marks = S.time.prod ν)
    (hp : ∀ w z, S.pre (w,z) = S.state w)
    (hx : ∀ᵐ w ∂S.time, 0 ≤ S.state w)
    (hj : ∀ᵐ p ∂S.marks, 0 ≤ S.jump p)
    (hf : ∀ᵐ w ∂S.time, Super ν F (S.state w) (S.drift w) (fun z => S.jump (w,z)))
    (hg : ∀ᵐ w ∂S.time, Super ν G (S.state w) (S.drift w) (fun z => S.jump (w,z)))
    (hF : ∀ x, 0 ≤ x → 0 < F.val x) (hG : ∀ x, 0 ≤ x → 0 < G.val x)
    (hm : Measurable (charge S F G)) (h : S.Law (geom F G)) :
    Integrable (charge S F G) S.marks ∧
      (∫ p, charge S F G p ∂S.marks) ≤ ∫ ω, (geom F G).val (S.left ω) ∂S.P := by
  let H := fun p => (geom F G).rem (S.pre p) (S.jump p)
  let D := fun w => (geom F G).dir (S.state w) (S.drift w)
  have hi : Integrable H (S.time.prod ν) := ht ▸ h.jumps
  have hd : Integrable D S.time := h.drift
  rw [ht] at hj ⊢
  have hb : ∀ᵐ w ∂S.time, Integrable (fun z => charge S F G (w,z)) ν ∧
      (∫ z, charge S F G (w,z) ∂ν) ≤ -(D w + ∫ z, H (w,z) ∂ν) := by
    filter_upwards [hx,Measure.ae_ae_of_ae_prod hj,hf,hg,hi.prod_right_ae] with w hw he h₁ h₂ hh
    simp only [charge,H,hp,D] at hh ⊢
    exact local_bound h₁ h₂ (hF _ hw) (hG _ hw) (he.mono fun _ hz =>
      ⟨(hF _ (add_nonneg hw hz)).le,(hG _ (add_nonneg hw hz)).le⟩) hh
  have hk := (hd.add hi.integral_prod_left).neg
  have hn p : 0 ≤ charge S F G p := gap_nn _ _ _ _
  have hc : Integrable (charge S F G) (S.time.prod ν) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨hb.mono fun _ hh => hh.1,hk.mono'
      (hm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_⟩
    filter_upwards [hb] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Real.norm_eq_abs,abs_of_nonneg (hn _)]
    exact hw.2
  refine ⟨hc,?_⟩
  rw [integral_prod _ hc]
  refine (integral_mono_ae hc.integral_prod_left hk (hb.mono fun _ hw => hw.2)).trans ?_
  simp only [Pi.neg_apply]
  rw [integral_neg,integral_add' hd hi.integral_prod_left,← integral_prod H hi,← ht]
  have h₀ : 0 ≤ ∫ ω, (geom F G).val (S.right ω) ∂S.P :=
    integral_nonneg fun _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  unfold D H
  linarith only [h.identity,h₀]

end StableHeat.Geometric

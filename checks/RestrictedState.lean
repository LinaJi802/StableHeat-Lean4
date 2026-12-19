import checks.PastContact

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

variable {H : Twin N μ η X Y ξ ξ'} [IsProbabilityMeasure P]
open Laplace


variable {b : ℝ × ℝ} {w₀ : Ω} {R D : ℝ} {p₀ : Mark}

local notation "Eᵇ" => earlyB X Y ξ ξ' a h (Prod.fst b) (Prod.snd b)
local notation "Vᵇ" => cone a ((Prod.fst b)+h) (Prod.snd b)
local notation "Xᵇ" => Laplace.G X Y a 1 h (Prod.fst b) (Prod.snd b)
local notation "Yᵇ" => currentExp Y Vᵇ
local notation "Zᵇ" => signedLog N (halfTime h b) Xᵇ Yᵇ Eᵇ
local notation "Z₀" => secondLog N X Y ξ ξ' h
local notation "Pᵇ" => fiber P X Y μ η a z h (Prod.fst b) (Prod.snd b)
local notation "Sᵇ" => record X Y ξ ξ' a z h Z₀
local notation "Gᵇ" => Laplace.jointLaw P X Y μ η a z h

omit [IsProbabilityMeasure P] in
lemma past_state (S : Segment N μ X ξ 1) (hr : 0 ≤ r) :
    ∃ W : Ω × ℝ → State, Measurable[(ℱ r).prod inferInstance] W ∧
      ∀ᵐ w ∂P, ∀ s ∈ Icc (0:ℝ) r, W (w,s) = X s w := by
  classical
  obtain ⟨A,ha,hm,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp S.cadlag)
  let X' : Path Ω := fun t w => if w ∈ A then μ else X t w
  have hu : ∀ t ≥ 0, Measurable[ℱ t] (X' t) := by
    intro t ht
    exact Measurable.ite (N.complete.measurableSet_of_null h₀ t) measurable_const (S.adapted t ht)
  have hc : ∀ w, IsCadlag (fun t => X' (max t 0) w) := by
    intro w
    by_cases hw : w ∈ A
    · simp only [X',ite_eq_left hw]
      exact continuous_const.isCadlag
    · simp only [X',ite_eq_right hw]
      exact not_not.mp (mt (@ha w) hw)
  refine ⟨_,Joint.joint_past hu hc hr,?_⟩
  filter_upwards [ae_iff.mpr (show P {w | ¬ w ∉ A} = 0 by simpa)] with w hw t ht
  simp only [X',min_eq_left ht.2,max_eq_left ht.1,ite_eq_right hw]

omit [IsProbabilityMeasure P] in
lemma past_mass [IsFiniteMeasure Q] (H : Twin N μ η X Y ξ ξ') (ha : Q ≪ P)
    (hr : 0 ≤ r) (c : ℝ) :
    Known Q ℱ r {w | ∃ t ∈ Ico (0:ℝ) r, c < capital X Y t w} := by
  obtain ⟨X',hx,hx'⟩ := past_state H.high hr
  obtain ⟨Y',hy,hy'⟩ := past_state H.low hr
  apply Known.above (M := fun w t => capital X Y t w)
    ((Cut.mass_meas.comp hx).sub (Cut.mass_meas.comp hy))
  filter_upwards [ha.ae_le hx',ha.ae_le hy'] with w hw hw' t ht
  simp only [Pi.sub_apply,Function.comp_apply,capital,hw _ (Ico_subset_Icc_self ht),hw' _ (Ico_subset_Icc_self ht)]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.past_state
#print axioms StableHeat.Growth.Sampling.Quadratic.past_mass


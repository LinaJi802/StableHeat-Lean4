import StableHeat.Statement.Small
import StableHeat.Rectangles.Integrated

/-! The expected total mass of jumps of size in [h^p,2h^p] on a
space-time rectangle, restricted to small densities. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]

/-- The intensity in this definition is the random counting measure itself.
The inner variable of bandSize is actual mass. -/
def massInBand (N : Rain a P 𝓖) (u : SpaceDensity Ω) (B : Set (ℝ × ℝ)) (D : Set ℝ)
    (h : ℝ) (w : Ω) : ℝ≥0∞ :=
  ∫⁻ p, {p : Mark | (p.1,p.2.1) ∈ B ∧ u p.1.toNNReal w p.2.1 ∈ D}.indicator
    (fun p => Mix.bandSize a h (u p.1.toNNReal w p.2.1 ^ (1/a) * p.2.2)) p ∂N.N w

lemma box_volume (hτ : 0 < τ) (hT : τ < T) (_hx : L < R) :
    spacetime (Icc τ T ×ˢ Icc L R) = ENNReal.ofReal ((T-τ)*(R-L)) := by
  rw [spacetime,Measure.prod_prod,Measure.restrict_apply measurableSet_Icc,
    inter_eq_self_of_subset_left (show Icc τ T ⊆ Ioi 0 from fun _ ht => hτ.trans_le ht.1),
    Real.volume_Icc,Real.volume_Icc,ENNReal.ofReal_mul (sub_pos.mpr hT).le]

lemma box_bound {x : ℝ} (hx : x ∈ Icc L R) : |x| ≤ max |L| |R| := by
  apply abs_le.mpr
  constructor
  · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hx.1)
  · exact hx.2.trans ((le_abs_self _).trans (le_max_right _ _))

lemma rescale_box {h k : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hT : τ < T)
    (hx : L < R) (hk : 0 < k) (hh : 0 < h) :
    ENNReal.ofReal (Mix.massFactor a*k*h^(Lambda a-1)) * spacetime (Icc τ T ×ˢ Icc L R) =
    ENNReal.ofReal ((Mix.massFactor a*k*((T-τ)*(R-L)))*h^(Lambda a-1)) := by
  have := Mix.massFactor_pos ha
  rw [box_volume hτ hT hx,← ENNReal.ofReal_mul (by positivity),mul_right_comm]

theorem small_jump_mass (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hμ : μ ≠ 0) (hτ : 0 < τ) (hT : τ < T) (hx : L < R) :
    ∃ θ ∈ Ioo (0:ℝ) 1, ∃ k > 0, ∃ K > 0, ∃ h₀ > 0, ∀ h ∈ Ioc (0:ℝ) h₀,
      ENNReal.ofReal (k*h^(eigenvalue a-1)) ≤
      (∫⁻ w, massInBand N u (Icc τ T ×ˢ Icc L R) (Icc (θ*h^γ a) (h^γ a)) h w ∂P) ∧
      (∫⁻ w, massInBand N u (Icc τ T ×ˢ Icc L R) (Icc (θ*h^γ a) (h^γ a)) h w ∂P) ≤
      (∫⁻ w, massInBand N u (Icc τ T ×ˢ Icc L R) (Ioc 0 (h^γ a)) h w ∂P) ∧
      (∫⁻ w, massInBand N u (Icc τ T ×ˢ Icc L R) (Ioc 0 (h^γ a)) h w ∂P) ≤
      ENNReal.ofReal (K*h^(eigenvalue a-1)) := by
  rw [eigenvalue_eq ha]
  have U := ((weakEquation_iff ha).mp S).extend.solution ha
  obtain ⟨θ,hθ,k,hk,K,hK,h₀,hh₀,hs⟩ := Mix.small_moment U ha hμ hτ hT.le (max |L| |R|)
  have hp := Mix.massFactor_pos ha
  have ht := sub_pos.mpr hT
  have hy := sub_pos.mpr hx
  refine ⟨θ,hθ,Mix.massFactor a*k*((T-τ)*(R-L)),by positivity,
    Mix.massFactor a*K*((T-τ)*(R-L)),by positivity,h₀,hh₀,fun h hh => ?_⟩
  rw [← rescale_box ha hτ hT hx hk hh.1,← rescale_box ha hτ hT hx hK hh.1]
  have hB : MeasurableSet (Icc τ T ×ˢ Icc L R) := measurableSet_Icc.prod measurableSet_Icc
  refine Mix.integrated_order U ha hh.1 hB hθ.1 k K ?_
  filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem hB] with v hv hm
  have hz := hv hm.1 (box_bound hm.2) h hh
  exact ⟨hz.1,hz.2.2⟩

theorem massInBand_measurable (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    {B : Set (ℝ × ℝ)} {D : Set ℝ} (hB : MeasurableSet B) (hD : MeasurableSet D) (h : ℝ) :
    AEMeasurable (massInBand N u B D h) P :=
  (N.extend.toNoise.compensation
    (Mix.jumpField_meas a h (((weakEquation_iff ha).mp S).extend.solution ha).predictable hB hD)).1

theorem critical_jump_mass (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hc : eigenvalue a = 1) (hμ : μ ≠ 0) (hτ : 0 < τ) (hT : τ < T) (hx : L < R) :
    ∃ k > 0, ∃ K > 0, ∃ h₀ > 0, ∀ h ∈ Ioc (0:ℝ) h₀,
      (∫⁻ w, massInBand N u (Icc τ T ×ˢ Icc L R) (Ioc 0 (h^γ a)) h w ∂P) ∈
        Icc (ENNReal.ofReal k) (ENNReal.ofReal K) := by
  obtain ⟨_,_,k,hk,K,hK,h₀,hh₀,he⟩ := small_jump_mass S ha hμ hτ hT hx
  refine ⟨k,hk,K,hK,h₀,hh₀,fun h hh => ?_⟩
  obtain ⟨hl,hm,hu⟩ := he h hh
  simpa only [mem_Icc,hc,sub_self,rpow_zero,mul_one] using And.intro (hl.trans hm) hu

end StableHeat.Statement

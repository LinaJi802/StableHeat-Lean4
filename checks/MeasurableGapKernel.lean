import checks.GapLaw
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

noncomputable section
namespace StableHeat.Growth.Laplace
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'} 

open scoped Classical
def pointLaw (P : Measure Ω) (X Y : Path Ω) (μ η : State) (a z h : ℝ) (b : ℝ × ℝ) :=
  if b ∈ rect then fiber P X Y μ η a z h b.1 b.2 else P

lemma pointLaw_eq (P : Measure Ω) (X Y : Path Ω) (μ η : State) (a z h : ℝ)
    {b : ℝ × ℝ} (hb : b ∈ rect) :
    pointLaw P X Y μ η a z h b = fiber P X Y μ η a z h b.1 b.2 := ite_eq_left hb

lemma point_meas (H : Twin N μ η X Y u u') (z h) :
    Measurable (pointLaw P X Y μ η a z h) := by
  obtain ⟨X',hx,hx'⟩ := version H.high
  obtain ⟨Y',hy,hy'⟩ := version H.low
  have ht : Measurable (fun b : (ℝ × ℝ) × Ω => b.1.1) := measurable_fst.fst
  have he : Measurable (fun b : (ℝ × ℝ) × Ω => b.1.2) := measurable_fst.snd
  have hs : Measurable (fun b : (ℝ × ℝ) × Ω => (b.2,b.1.1)) := measurable_snd.prodMk ht
  have hm : Measurable (terminal X' Y' a z h) :=
    ((moving H.ha (hy.comp hs) (ht.add measurable_const) he ht).sub
      (moving H.ha (hx.comp hs) (ht.add measurable_const) he ht)).div_const z
  have hu : Measurable (fun b : ℝ × ℝ => fiber P X' Y' μ η a z h b.1 b.2) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [fiber,withDensity_apply _ hA]
    exact (hm.div ((initial_meas H.ha μ η z h).comp measurable_fst)).ennreal_ofReal.lintegral_prod_right
  have heq : pointLaw P X Y μ η a z h =
      fun b : ℝ × ℝ => if b ∈ rect then fiber P X' Y' μ η a z h b.1 b.2 else P := by
    funext b
    unfold pointLaw
    split
    · rename_i hb
      have hb₀ : 0 ≤ b.1 := le_trans (by norm_num) hb.1.1
      apply withDensity_congr_ae
      filter_upwards [hx',hy'] with w hw hw'
      simp only [G,hw _ hb₀,hw' _ hb₀]
    rfl
  rw [heq]
  exact Measurable.ite (measurableSet_Icc.prod measurableSet_Icc) hu measurable_const

def sampledKernel (H : Twin N μ η X Y u u') (z h : ℝ) :
    ProbabilityTheory.Kernel (ℝ × ℝ) Ω :=
  ⟨pointLaw P X Y μ η a z h,point_meas H z h⟩

end StableHeat.Growth.Laplace

#print axioms StableHeat.Growth.Laplace.pointLaw_eq
#print axioms StableHeat.Growth.Laplace.point_meas
#print axioms StableHeat.Growth.Laplace.sampledKernel


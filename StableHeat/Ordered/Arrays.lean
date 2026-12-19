import StableHeat.Ordered.Twin

/-! Two observations of the smaller solution, and the difference of a common observation. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}


open Jet (Tri Vec apart)
def react (a : ℝ) (F : SpaceTime) : SpaceTime := fun t => source a (F t)
def plan (P : Measure Ω) (a s t T : ℝ) (F G : SpaceTime) (X Y : Path Ω) (u u' : Density Ω) :=
  Ito.sample P a s t (Ito.turn T (left F)) (Ito.turn T (right F G))
    (Ito.turn T (left (react a F))) (Ito.turn T (right (react a F) (react a G))) X Y u u'
def seen (V W : ℝ → ℝ) (μ η : State) : Vec Tri := ![difference μ η V,eval η V,eval η W]

variable {F G : SpaceTime}

lemma left_flow (hF : Flow F (react a F)) (i) :
    Flow (left F i) (left (react a F) i) := by
  fin_cases i
  · exact hF
  · exact Ito.zero_flow
  · exact Ito.zero_flow

lemma right_flow (hF : Flow F (react a F)) (hG : Flow G (react a G)) (i) :
    Flow (right F G i) (right (react a F) (react a G) i) := by
  fin_cases i
  · exact Ito.zero_flow
  · exact hF
  · exact hG

omit m in
lemma read_end (F G : SpaceTime) (T r) (X Y : Path Ω) (ω) :
    apart (Ito.endpoint (Ito.turn T (left F)) (Ito.turn T (right F G)) X Y r ω) =
      seen (F (T-r)) (G (T-r)) (X r ω) (Y r ω) := by
  funext i
  fin_cases i <;> simp [apart,Ito.endpoint,Ito.turn,SPDE.reverse,seen,difference,left,right,
    Ito.zero,eval]

omit m in
lemma read_dens (F G : SpaceTime) (T) (u v : Density Ω) (w) :
    apart (Ito.observe (Ito.turn T (left F)) (Ito.turn T (right F G)) u v w) =
      stateVec (F (T-w.2)) (G (T-w.2)) (u w.2 w.1) (v w.2 w.1) := by
  funext i
  fin_cases i <;> simp [apart,Ito.observe,Ito.values,Ito.turn,SPDE.reverse,
    stateVec,spread,left,right,Ito.zero,pair]

omit m in
lemma read_jump (F G : SpaceTime) (a T) (u v : Density Ω) (p) :
    apart (Ito.jump a (Ito.turn T (left F)) (Ito.turn T (right F G)) u v p) =
      impact a (F (T-p.1.2)) (G (T-p.1.2)) (u p.1.2 p.1.1) (v p.1.2 p.1.1) p.2 := by
  funext i
  fin_cases i <;> simp [apart,Ito.jump,Ito.increments,Ito.turn,SPDE.reverse,
    impact,left,right,Ito.zero,base,offset,Dynkin.amp]
  ring

lemma triple_nn {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (0 : Vec Tri) ≤ ![x,y,z] := by
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

lemma flow_data (hf : Flow F (react a F)) (t) : Data (F t) := ⟨hf.base.bb _,hf.nn _⟩

namespace Twin

omit [IsProbabilityMeasure P] in
lemma nested (H : Twin N μ η X Y u u') (hF : Flow F (react a F)) (hG : Flow G (react a G))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (T) (A : Set Ω) :
    Jet.Nested (plan (P.restrict A) a s t T F G X Y u u') := by
  have he {r} (hr : r ∈ Icc (0:ℝ) 1) :
      ∀ᵐ ω ∂P.restrict A, 0 ≤ apart (Ito.endpoint
        (Ito.turn T (left F)) (Ito.turn T (right F G)) X Y r ω) := by
    filter_upwards [ae_restrict_of_ae H.order] with ω hw
    rw [read_end]
    exact triple_nn (nonneg (hw r hr) (flow_data hF _))
      (eval_nn _ (hF.nn _)) (eval_nn _ (hG.nn _))
  have hv : ∀ᵐ w ∂clock (P.restrict A) s t,
      0 ≤ apart (Ito.observe (Ito.turn T (left F)) (Ito.turn T (right F G)) u u' w) := by
    filter_upwards [ae_mono (clock_le Measure.restrict_le_self) (H.scene hs ht)] with w hw
    rw [read_dens]
    exact triple_nn (hw.nn (flow_data hF _)) (hw.low.pair_nn (hF.nn _)) (hw.low.pair_nn (hG.nn _))
  refine ⟨he ⟨hs,hst.trans ht⟩,he ⟨hs.trans hst,ht⟩,hv,Measure.quasiMeasurePreserving_fst.ae hv,?_⟩
  apply ae_mono (Ito.marks_le Measure.restrict_le_self)
  filter_upwards [H.mark_order hs ht,Ito.marks_pos P a s t] with p hp hz
  simp only [plan,Ito.sample,read_jump]
  have hv := H.low.nonneg p.1.2 p.1.1 p.2.1
  exact triple_nn (mul_nonneg (offset_nn (zero_lt_one.trans H.ha.1) hv hp (hF.nn _ _)) hz.le)
    (mul_nonneg (mul_nonneg (hF.nn _ _) (root_nonneg _ hv)) hz.le)
    (mul_nonneg (mul_nonneg (hG.nn _ _) (root_nonneg _ hv)) hz.le)

lemma law (H : Twin N μ η X Y u u') (hF : Flow F (react a F)) (hG : Flow G (react a G))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hT : t ≤ T) (hA : MeasurableSet[ℱ s] A)
    (hb : Mode b) (hd : 0 < δ) :
    (plan (P.restrict A) a s t T F G X Y u u').Law (Jet.pull (test δ b)) := by
  have hp := left_flow hF
  have hq := right_flow hF hG
  exact Jet.Nested.law (Ito.valid_on Measure.restrict_le_self (H.high.shrink ht) (H.low.shrink ht) H.ha
    (Ito.family hp T) (Ito.family hq T) hs) (H.nested hF hG hs hst ht T A)
    (fun _ hj => Ito.mild_on hA (H.high.shrink ht) (H.low.shrink ht) H.ha hp hq hs hst hT hj) (test_gen hd hb)

end Twin
end StableHeat.Growth

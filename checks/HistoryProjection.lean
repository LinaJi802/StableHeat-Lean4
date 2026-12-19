import checks.OpenWindows

noncomputable section
namespace StableHeat.Cut.WindowLimit
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Joint (spanTime strip panel Lone pack push)
open Manuscript.Mesh (Timeline time_distance timePack timePack_coe timePack_meas)
open scoped Manuscript.Mesh Joint
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {u v : Timeline 1} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {Z : Ω → Timeline 1}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State}
local notation "p₀" => StableHeat.p

def history (U V : Density Ω) (h : ℝ) (w : Ω) :=
  timePack 1 ((Iic h).indicator (fun r => total (U r w)-total (V r w)))

lemma past_total (hu : Predictable ℱ U) : Past ℱ (fun q => total (U q.2 q.1)) := by
  let _ : MeasurableSpace (ℝ × Ω) := SPDE.pred ℱ
  exact hu.stronglyMeasurable.integral_prod_right'.measurable

lemma clipped_meas (hu : Predictable ℱ U) (h : ℝ) :
    @Measurable (Ω × ℝ) ℝ ((ℱ h).prod inferInstance) _
      (fun q => total (U (min q.2 h) q.1)) := by
  have hm := past_total hu
  unfold Past at hm
  have hc := hm.comp (cut_meas ℱ h)
  exact hc

lemma history_meas (hu : Predictable ℱ U) (hv : Predictable ℱ V) (h : ℝ) :
    Measurable[ℱ h] (history U V h) := by
  have hc := clipped_meas hu h
  have hd := clipped_meas hv h
  let _ : MeasurableSpace Ω := ℱ h
  apply timePack_meas
  have h' := (hc.sub hd).indicator (measurableSet_Iic (a := h) |>.preimage
    (measurable_snd (α := Ω)))
  convert h' using 1
  funext ⟨w,t⟩
  by_cases ht : t ≤ h <;> simp [Function.uncurry,ht]

omit mΩ in
lemma history_coe {w : Ω} (hu : Integrable (panel U w) (strip 1))
    (hv : Integrable (panel V w) (strip 1)) (h : ℝ) :
    ⇑(history U V h w) =ᵐ[spanTime 1] (Iic h).indicator ⇑(diffTotal U V w) := by
  have he : ⇑(diffTotal U V w) =ᵐ[spanTime 1] fun t => total (U t w)-total (V t w) :=
    (Lp.coeFn_sub _ _).trans ((totalPath_eq hu).sub (totalPath_eq hv))
  have hi := ((L1.integrable_coeFn _).congr he).indicator (measurableSet_Iic (a := h))
  refine (timePack_coe hi).trans ?_
  filter_upwards [he] with t ht
  simp only [indicator_apply,ht]

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.past_total
#print axioms StableHeat.Cut.WindowLimit.clipped_meas
#print axioms StableHeat.Cut.WindowLimit.history_meas
#print axioms StableHeat.Cut.WindowLimit.history_coe


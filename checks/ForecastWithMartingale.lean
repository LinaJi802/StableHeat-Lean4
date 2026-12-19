import checks.ConditionalNetIntegral

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}


open ProbabilityTheory
variable {f g : ℝ → ℝ} {L R h : ℝ} {A : Set World}
  {D E : ℝ → ℝ} {S S' : Finset ℝ}

lemma forecast_with_noise {N : ℝ → World → ℝ} {X Y Z : World → ℝ}
    (hm : Martingale (fun t : ℝ≥0 => N t) (HalfLine.shorten (flow a)) (base a))
    (hs : 0 ≤ s) (ht : s ≤ t) (hx : Measurable[flow a s] X)
    (hi : Integrable X (base a)) (hj : Integrable Y (base a)) (hk : Integrable Z (base a))
    (he : Z ≤ᵐ[base a] X + K • Y + (N t - N s)) :
    (base a)[Z | flow a s] ≤ᵐ[base a] X + K • (base a)[Y | flow a s] := by
  have hr : Integrable (N t) (base a) := hm.integrable ⟨t,hs.trans ht⟩
  have hl : Integrable (N s) (base a) := hm.integrable ⟨s,hs⟩
  have hu : StronglyMeasurable[flow a s] (N s) := hm.stronglyAdapted ⟨s,hs⟩
  have hm' : (base a)[N t | flow a s] =ᵐ[base a] N s :=
    hm.condExp_ae_eq (i := ⟨s,hs⟩) (j := ⟨t,hs.trans ht⟩) ht
  have hy : Integrable (K • Y) (base a) := hj.const_mul K
  have h₁ := condExp_add (hi.add hy) (hr.sub hl) (flow a s)
  have h₂ := condExp_add hi hy (flow a s)
  have h₃ := condExp_sub hr hl (flow a s)
  rw [condExp_of_stronglyMeasurable ((flow a).le _) hx.stronglyMeasurable hi] at h₂
  rw [condExp_of_stronglyMeasurable ((flow a).le _) hu hl] at h₃
  filter_upwards [condExp_mono (m := flow a s) hk
    ((hi.add hy).add (hr.sub hl)) he,
    h₁,h₂,h₃,hm',condExp_smul (μ := base a) K Y (flow a s)] with w h h1 h2 h3 h4 h5
  refine h.trans_eq ?_
  simp only [Pi.add_apply,Pi.sub_apply] at *
  rw [h1,h2,h3,h4,h5,sub_self,add_zero]

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.forecast_with_noise


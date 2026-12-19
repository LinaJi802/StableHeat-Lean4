import checks.FreeEnergy

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)

namespace Subheat
variable (U : Subheat s u)
include U

lemma loss_integral (hs : 0 < s) (ht : s < t) (hm : MemLp (state u s) 2 m) :
    Integrable (lossAt u s t) ∧
      (∫ x, lossAt u s t x) = (freeEnergy u s t - energy u t)/(t-s) := by
  have hp := hs.trans ht
  have hf := P_meas (U.data le_rfl).meas (t-s)
  have hg := (U.data ht.le).meas
  have h₁ := (Gap.renorm_mem hp hf).mp (U.free_mem hs ht hm)
  have h₂ := (Gap.renorm_mem hp hg).mp (U.sandwiched hs ht hm).1
  have he : lossAt u s t = fun x =>
      (P (t-s) (u s) x ^ 2 / Heat.K t x - u t x ^ 2 / Heat.K t x)/(t-s) :=
    funext fun x => by rw [lossAt,sub_div]
  rw [he]
  refine ⟨(h₁.sub h₂).div_const _,?_⟩
  rw [integral_div,integral_sub h₁ h₂,freeEnergy,step,energy,state,
    Gap.renorm_norm hp hf,Gap.renorm_norm hp hg]

theorem sink_energy (hs : 0 < s) (hm : MemLp (state u s) 2 m)
    (hk : ContinuousOn (uncurry k) (Ici s ×ˢ univ))
    (hn : ∀ t ≥ s, ∀ x, 0 ≤ k t x)
    (h : ∀ t > s, ∀ y, U.heat.residual t y ≤ -k t y)
    (hi : Integrable (fun x => k s x * (2*u s x/Heat.K s x)))
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] s, (∫ x, k s x * (2*u s x/Heat.K s x))-ε ≤
      (freeEnergy u s t-energy u t)/(t-s) := by
  have hv := fatou_right (s:=s) (F:=lossAt u s) hi
    (fun x => mul_nonneg (hn _ le_rfl _)
      (div_nonneg (mul_nonneg zero_le_two (U.nn _ le_rfl _)) (K_pos hs _).le))
    (fun t ht => loss_meas (U.data le_rfl).meas (U.data ht.le).meas)
    (fun x => U.loss_lower hs (hk (x:=(s,x)) ⟨self_mem_Ici,mem_univ _⟩) hn h)
    (fun t ht => (U.loss_integral hs ht hm).1) (fun _ ht => U.loss_nonneg hs ht) hε
  filter_upwards [self_mem_nhdsWithin,hv] with t ht ht'
  exact ht'.trans_eq (U.loss_integral hs ht hm).2

end Subheat

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.Subheat.loss_integral
#print axioms Manuscript.LinearEstimate.Subheat.sink_energy


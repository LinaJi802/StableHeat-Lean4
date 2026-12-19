import checks.BlendTransit

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {f g e d : Surface} {b c h x : ℝ}

lemma profile_transport (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (x : ℝ) :
    transported a r x (StableHeat.F a) = Growth.source a (infiniteTest a r x) := by
  funext y
  rw [Growth.source,rpow_split ha.1 ((infinite_data ha hr x).nn y),infiniteTest,
    factor_power ha.1 hr ((spectral.1 a ha).positive _).le,transported,zoom,profile_move ha,
    damp,coord,show 1/p a = a-1 by simp [p]]
  ring

lemma profile_transit (ha : a ∈ Ioo (1:ℝ) 2) (ht : T < t) (x : ℝ) :
    Transit T (slide a t x (StableHeat.F a)) (slideOp a t x (StableHeat.F a)) := by
  obtain ⟨hm,F,hF,he⟩ := cone_flow ha x ht
  refine ⟨hm,?_,⟨_,_,hF,?_⟩,?_⟩
  · have hc : Measurable (StableHeat.F a) := (spectral.1 a ha).smooth.continuous.measurable
    have hd : Measurable (Sampling.move a (StableHeat.F a)) := by
      simp_rw [show Sampling.move a (StableHeat.F a) =
        fun y => damp a y * StableHeat.F a y from funext (profile_move ha)]
      exact (hc.pow_const _).mul hc
    unfold Function.uncurry slideOp transported zoom coord
    fun_prop
  · intro s hs
    refine ⟨he s hs,?_⟩
    rw [slideOp,profile_transport ha (sub_pos.mpr (hs.2.trans_lt ht))]
    exact congrArg (Growth.source a) (he s hs)
  intro s hs l hl U μ hu
  have h₁ : Tendsto (fun r => t-r) l (𝓝 (t-s)) :=
    (tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)).const_sub _
  exact Laplace.moving_lim ha hu h₁ (sub_pos.mpr (hs.2.trans_lt ht)) x

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.profile_transport
#print axioms StableHeat.Growth.Sampling.Quadratic.profile_transit


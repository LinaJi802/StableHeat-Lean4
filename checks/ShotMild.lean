import checks.ShotBackward

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Cut Cloud Heat Levy
variable {a d T t s r b x y h : ℝ} {μ η : SPDE.State} {ω : World} {p : Mark}

theorem shot_mild (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : SPDE.State)
    (ht : 0 < t) (x) :
    ∀ᵐ ω ∂base a, density a d μ t ω x =
      M t x μ + centered a (shot a d μ t x t) ω := by
  obtain ⟨q,hq⟩ := Filter.exists_seq_tendsto (𝓝[<] t)
  have hm : ∀ᵐ ω ∂base a, ∀ n, q n ∈ Ico 0 t →
      M (t-q n) x (state a d μ (q n) ω) - M t x μ = centered a (shot a d μ t x (q n)) ω := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases h : q n ∈ Ico 0 t
    · exact (shot_backward ha hd μ h.1 h.2 x).mono fun _ he _ => he
    exact ae_of_all _ fun _ he => (h he).elim
  filter_upwards [hm,Cut.good ha hd μ,compensated_shot_limit ha hd μ ht x] with ω he hw hc
  have hu := (preheat_limit (zero_lt_one.trans ha.1) hd.le hw ht x).comp hq
  apply tendsto_nhds_unique hu
  refine (tendsto_const_nhds.add (hc.comp hq)).congr' ?_
  filter_upwards [hq.eventually (self_mem_nhdsWithin), hq.eventually
    (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht))] with n hn hn'
  exact (sub_eq_iff_eq_add'.mp (he n ⟨le_of_lt hn',hn⟩)).symm

theorem shot_closed (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : SPDE.State)
    (ht : 0 < t) (x) :
    Poisson.IsIntegral (noise a) True 0 t (shot a d μ t x t ∘ project a)
      (centered a (shot a d μ t x t) ∘ project a) :=
  (shot_aware ha hd μ ht x).stochastic (reward_known _ _ _ _ _ (interiorK_meas t x))
    le_rfl ht.le (reward_time _ _ _ _ _ _) (fun _ => shot_nn _ _ _ _ _ _)

end Details

end Manuscript

#print axioms Manuscript.Details.shot_mild
#print axioms Manuscript.Details.shot_closed


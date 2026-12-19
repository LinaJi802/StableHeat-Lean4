import checks.OpenComplement

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}


lemma fail_from_right (hc : regularPair X) (ho : ∀ v, Ordered (X v))
    (ht : 0 ≤ t) (hf : ¬ insideBall x r (X t)) :
    ∀ᶠ v in 𝓝[>] t, ¬ insideBall x r (X v) := by
  have hv : Tendsto X (𝓝[>] t) (𝓝 (X t)) := by
    have h := (hc t).tendsto
    rw [max_eq_left ht] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hh
    rw [max_eq_left (ht.trans (le_of_lt hh))]
  have hl := not_le.mp (mt (inside_outside (ho t)).mpr hf)
  obtain ⟨y,hy,hz⟩ := exists_between hl
  filter_upwards [outside_lower (ho t) hv (.of_forall ho) hz,
    (((net_cont.tendsto _).comp hv).div_const 4).eventually (gt_mem_nhds hy)]
    with v h₁ h₂
  exact mt (inside_outside (ho v)).mp (not_le.mpr (lt_trans h₂ h₁))

theorem inside_by_rationals (h : ∀ q, covered x r (X (checkTime 0 T q)))
    (hc : regularPair X) (ho : ∀ v, Ordered (X v)) (ht : t ∈ Icc 0 T) :
    insideBall x r (X t) := by
  have hm (q) := (covered_iff (ho _)).mp (h q)
  rcases ht.2.eq_or_lt with he|he
  · obtain ⟨q,hq⟩ := exists_rat_gt T
    simpa only [he,checkTime,min_eq_left (hq.le.trans (le_max_right _ _))] using hm q
  by_contra hf
  obtain ⟨v,hv,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (fail_from_right hc ho ht.1 hf)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (show t < v from hv) he)
  have hh := hm q
  rw [checkTime,max_eq_right (ht.1.trans hq.le),
    min_eq_right (hq'.le.trans (min_le_right ..))] at hh
  exact hu (show (q:ℝ) ∈ Ioc t v from ⟨hq,hq'.le.trans (min_le_left ..)⟩) hh

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.fail_from_right
#print axioms StableHeat.Cut.Concentration.inside_by_rationals


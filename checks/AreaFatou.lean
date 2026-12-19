import checks.UniformSeparation

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}

lemma cutoff_budget (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : State) :
    Budget (base a) (Area.cutoff a μ d) (2*mass μ) := by
  let Z := fun z : ℝ × World => mass (state a d μ z.1 z.2)
  have hm : Measurable Z := mass_meas.comp (mstate a d μ measurable_fst measurable_snd)
  have ht : ∀ᵐ t ∂Area.time, 0 ≤ t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => zero_le_one.trans h.1.le
  have hi := Budget.uniform hm (fun _ => mass_nn _) (mass_nn μ)
      (ht.mono fun _ hs => mass_moment ha hd μ hs)
  have he : Area.cutoff a μ d = fun w => ∫ t, Z (t,w) ∂Area.time :=
    funext fun _ => integral_Icc_eq_integral_Ioc
  have hb : Area.time.real univ = 2 := by
    rw [Area.time,measureReal_restrict_apply MeasurableSet.univ,univ_inter,Area.band,Real.volume_real_Ioc]
    norm_num
  rw [he]
  refine ⟨ae_of_all _ (fun w => integral_nonneg fun _ => mass_nn _),hi.int.integral_prod_right,?_⟩
  rw [← integral_prod_symm _ hi.int,← hb]
  exact hi.le

variable {D₀ : ℕ → ℝ} {Z : World → ℝ}

theorem area_fatou (ha : a ∈ Ioo (1:ℝ) 2) (hd : ∀ n, 0 < D₀ n)
    (he : TendstoInMeasure (base a) (fun n => Area.cutoff a μ (D₀ n)) atTop Z) :
    Integrable Z (base a) ∧ (∫ w, Z w ∂base a) ≤ 2*mass μ := by
  obtain ⟨φ,_,hφ⟩ := he.exists_seq_tendsto_ae
  have h n := cutoff_budget ha (hd (φ n)) μ
  exact fatou_bound (fun n => (h n).int) (fun n => (h n).nn) hφ (fun n => (h n).le)

/-- The limit may initially be given only up to a null set. -/
theorem no_probability_limit (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0)
    (hd : ∀ n, 0 < D₀ n) (ht : Tendsto D₀ atTop (𝓝 0)) (Z : World → ℝ) :
    ¬TendstoInMeasure (base a) (fun n => Area.cutoff a μ (D₀ n)) atTop Z := by
  intro he
  obtain ⟨ξ,hξ,h⟩ := uniform_avoidance ha hl hμ
  have hi := (area_fatou ha hd he).1
  let V := hi.aestronglyMeasurable.mk Z
  have hv : Z =ᵐ[base a] V := hi.aestronglyMeasurable.ae_eq_mk
  have ht' : Tendsto D₀ atTop (𝓝[>] (0:ℝ)) := tendsto_inf.mpr ⟨ht,tendsto_principal.mpr (.of_forall hd)⟩
  have hp := ht'.eventually (h V hi.aestronglyMeasurable.measurable_mk (hi.congr hv))
  have hu := (tendstoInMeasure_iff_measureReal_dist.mp (he.congr_right hv) ξ hξ).eventually
    (gt_mem_nhds hξ)
  obtain ⟨n,h₁,h₂⟩ := (hp.and hu).exists
  refine (h₁.trans_le (measureReal_mono ?_)).not_ge h₂.le
  intro w hw
  change ξ ≤ dist (Area.cutoff a μ (D₀ n) w) (V w)
  rw [Real.dist_eq]
  exact le_of_lt hw

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.cutoff_budget
#print axioms StableHeat.Cut.Ranked.area_fatou
#print axioms StableHeat.Cut.Ranked.no_probability_limit


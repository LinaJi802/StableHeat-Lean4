import StableHeat.SPDE.Mass

/-! The zero initial state in Theorem 1.2. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set MeasureTheory Filter Topology Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {a t : ℝ} {N : Noise a P ℱ} {X Y : Path Ω} {μ : State}
  {u v : Density Ω}

lemma of_fixed_times (hx : ∀ᵐ ω ∂P, IsCadlag (fun t => X (max t 0) ω))
    (hy : ∀ᵐ ω ∂P, IsCadlag (fun t => Y (max t 0) ω))
    (h : ∀ t ≥ 0, X t =ᵐ[P] Y t) :
    Indistinguishable P X Y := by
  have e : ∀ᵐ ω ∂P, ∀ q : ℚ, X (max (q:ℝ) 0) ω = Y (max (q:ℝ) 0) ω :=
    ae_all_iff.mpr fun q => h _ (le_max_right _ _)
  filter_upwards [hx,hy,e] with ω hf hg he
  intro t ht
  have hk : X (max t 0) ω = Y (max t 0) ω := by
    apply tendsto_nhds_unique_of_frequently_eq
      (hf.isRightContinuous t).tendsto (hg.isRightContinuous t).tendsto
    intro hbad
    obtain ⟨b,hb,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hbad
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show t < b from hb)
    exact hu (show (q:ℝ) ∈ Ioc t b from ⟨hq,hq'.le⟩) (he q)
  rwa [max_eq_left ht] at hk

theorem zero_solves (N : Noise a P ℱ) (ha : 1 < a) :
    Solution N 0 (fun _ _ => 0) (fun _ _ _ => 0) := by
  let τ : ℕ → Ω → ℝ := fun n _ => n
  have hl : Localization P ℱ (fun _ _ => 0) τ := by
    refine ⟨fun _ => isStoppingTime_const _ _,fun n _ => ⟨Nat.cast_nonneg _,le_rfl⟩,
      fun _ => fun _ _ h => Nat.cast_le.mpr h,ae_of_all _ fun _ => tendsto_natCast_atTop_atTop,
      fun n => ae_of_all _ fun _ => ?_⟩
    simp [mass]
  refine ⟨fun _ _ => measurable_const,ae_of_all _ fun _ => IsCadlag.const,
    ae_of_all _ fun _ => rfl,fun _ _ _ => le_rfl,measurable_const,
    ae_of_all _ fun _ => ?_,τ,hl,fun n φ _ s _ t _ => ?_⟩
  · simp
  · have hp := (one_div_pos.mpr (zero_lt_one.trans ha)).ne'
    convert Poisson.zero N (∀ y, 0 ≤ φ y) s t using 1
    · ext ω p
      simp only [integrand,zero_rpow hp,mul_zero,zero_mul,ite_self]
    · ext ω
      simp [innovation,drift,eval]

variable [IsProbabilityMeasure P]

theorem Solution.zero_fixed (h : Solution N 0 X u) (ht : 0 ≤ t) :
    X t =ᵐ[P] (fun _ => 0) := by
  obtain ⟨hi,he⟩ := h.mass_bound ht
  have hn : 0 ≤ (fun ω => mass (X t ω)) := fun _ => mass_nn _
  rw [(mass_zero 0).mpr rfl] at he
  have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp
    (he.antisymm (integral_nonneg fun _ => mass_nn _))
  exact hz.mono fun ω hw => (mass_zero _).mp hw

theorem Solution.zero_path (h : Solution N 0 X u) :
    ∀ᵐ ω ∂P, ∀ t ≥ 0, X t ω = 0 :=
  of_fixed_times (Y := fun _ _ => 0) h.cadlag (ae_of_all _ fun _ => IsCadlag.const)
    (fun _ ht => h.zero_fixed ht)

theorem zero_unique (a : ℝ) : UniqueAt a 0 := by
  intro Ω m P hP ℱ N X Y u v hX hY
  filter_upwards [hX.zero_path,hY.zero_path] with ω hx hy
  exact fun t ht => (hx t ht).trans (hy t ht).symm

end StableHeat.SPDE

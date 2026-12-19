import StableHeat.Picard.Activity

/-! A locally finite set of effective atoms, simultaneously on all
bounded time horizons. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud
open scoped ENNReal
variable {a d T : ℝ} {μ : State} {ω : World} {p : Mark}

structure Good (a d : ℝ) (μ : State) (ω : World) : Prop where
  marks : ∀ᵐ p ∂N ω, (0 < p.1 ∧ 0 < p.2.2) ∧
    (N ω {p} = 1 ∧ N ω (level p.1) = 1) ∧ limit a d μ ω p.1 p.2.1 ≠ ∞
  finite : ∀ T, N ω (live a d T μ ω) < ∞

lemma live_mono (a d μ ω) : Monotone (fun T => live a d T μ ω) :=
  fun _ _ h _ hp => ⟨⟨hp.1.1,hp.1.2.trans h⟩,hp.2⟩

theorem good (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) : ∀ᵐ ω ∂base a, Good a d μ ω := by
  have hu : ∀ᵐ ω ∂base a, ∀ᵐ p ∂N ω, limit a d μ ω p.1 p.2.1 ≠ ∞ := by
    apply ae_points (m := intensity a)
    · have h := (mlimit a d μ).comp (S := World × Mark)
        measurable_fst measurable_snd.fst measurable_snd.snd.fst
      simpa only [not_ne_iff, Set.preimage, Set.mem_singleton_iff] using h (measurableSet_singleton ∞)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with p hp
    filter_upwards [(control ha hd μ).finite hp p.2.1 (mlimit a d μ)] with ω hw
    exact (show limit a d μ (mark a ω p) p.1 p.2.1 ≠ ∞ by
      rw [limit_before a d μ ω _ _ p le_rfl]; exact hw)
  have hf : ∀ᵐ ω ∂base a, ∀ n : ℕ, N ω (live a d n μ ω) < ∞ :=
    ae_all_iff.mpr fun n => finite_activity ha hd μ n
  filter_upwards [Cloud.support a,Cloud.simple a,hu,hf] with ω hs hi ht hv
  refine ⟨hs.and (hi.and ht),fun T => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt T
  exact (measure_mono (live_mono a d μ ω hn.le)).trans_lt (hv n)

lemma Good.atPoint (h : Good a d μ ω) (hp : N ω {p} ≠ 0) :
    (0 < p.1 ∧ 0 < p.2.2) ∧
    (N ω {p} = 1 ∧ N ω (level p.1) = 1) ∧ limit a d μ ω p.1 p.2.1 ≠ ∞ := by
  by_contra hn
  exact hp (measure_mono_null (singleton_subset_iff.mpr hn) (ae_iff.mp h.marks))

def active (a d T : ℝ) (μ : State) (ω : World) :=
  {p | p ∈ live a d T μ ω ∧ N ω {p} = 1}

lemma finite_atoms {m : Measure Mark} {A : Set Mark} (hA : m A < ∞) :
    {p | p ∈ A ∧ m {p} = 1}.Finite := by
  classical
  by_contra hi
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hA.ne
  obtain ⟨B,hb,hf,hc⟩ := Set.Infinite.exists_subset_ncard_eq hi n
  have he : m B = n := by
    rw [← hf.coe_toFinset,← setLIntegral_one,lintegral_finset]
    calc
      _ = ∑ _ ∈ hf.toFinset, (1:ℝ≥0∞) := Finset.sum_congr rfl fun p hp => by
        rw [(hb (hf.mem_toFinset.mp hp)).2,one_mul]
      _ = _ := by simp [← hc,Set.ncard_eq_toFinset_card _ hf]
  exact hn.not_ge (he.symm.trans_le (measure_mono (fun _ hp => (hb hp).1)))

lemma Good.active_finite (h : Good a d μ ω) (T) : (active a d T μ ω).Finite :=
  finite_atoms (h.finite _)

lemma Good.bill_eq (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d)
    (hp : N ω {p} ≠ 0) :
    bill a d μ ω p = ENNReal.ofReal (J a d (density a d μ p.1 ω p.2.1) p.2.2) :=
  jump_real ha hd (h.atPoint hp).1.2.le (h.atPoint hp).2.2

end StableHeat.Cut

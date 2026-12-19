import StableHeat.Loeb.Projection

/-! Conditional identities pass to internal events, then to the full generated past. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} {r : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {X Y : ℕ → Ω → ℝ} {x y : Sample Ω → ℝ} {C ε : ℝ}


lemma UI.fixed {f : Ω → ℝ} (hm : Measurable f) (hi : Integrable f P) :
    UI P (fun _ => f) := by
  refine ⟨fun _ => hm,fun ε he => ?_⟩
  let F := fun n : ℕ => fun ω => max (|f ω| -(n : ℝ)) 0
  have hu (n) : Integrable (F n) P := (hi.abs.sub (integrable_const _)).pos_part
  have ht : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (hu n).1) hi.abs
      (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · rw [norm_eq_abs,abs_of_nonneg (show 0 ≤ F n ω from le_max_right _ _)]
      exact max_le (sub_le_self _ (Nat.cast_nonneg _)) (abs_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |f ω|)] with n hn
      exact (max_eq_right (sub_nonpos.mpr hn)).symm
  rw [integral_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (ge_mem_nhds he)).exists
  exact ⟨n,Nat.cast_nonneg _,fun _ => ⟨ae_of_all _ fun _ => le_max_right _ _,hu n,hn⟩⟩

omit [IsProbabilityMeasure P] in
lemma UI.ind (h : UI P X) {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) :
    UI P (fun n => (A n).indicator (X n)) := by
  refine h.mono (fun n => (h.meas n).indicator (hA n)) fun n => ae_of_all _ fun ω => ?_
  by_cases hw : ω ∈ A n <;> simp [hw]

lemma ind_mul {S : Type*} (D : Set S) (f : S → ℝ) (w : S) :
      D.indicator (fun _ => (1:ℝ)) w * f w = D.indicator f w := by
    by_cases hw : w ∈ D <;> simp [hw]

lemma Tracks.ind (h : Tracks P X x) (A : ℕ → Set Ω) :
    Tracks P (fun n => (A n).indicator (X n)) ((ev A).indicator x) := by
  simpa only [ind_mul] using (Tracks.event_indicator P A 1).mul h

lemma UI.set_limit (h : UI P X) (ht : Tracks P X x) (hx : Measurable x)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) :
    Tendsto (fun n => ∫ ω in A n, X n ω ∂P) L (𝓝 (∫ w in ev A, x w ∂law P)) := by
  have he := (h.ind hA).expect (ht.ind A) (hx.indicator (mev hA))
  simpa only [integral_indicator (hA _),integral_indicator (mev hA)] using he

lemma cond_ext (hr : r ≤ m) (hx : Integrable x (law P)) (hy : Integrable y (law P))
    (he : ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet[r] (A n)) →
      (∫ w in ev A, x w ∂law P) = ∫ w in ev A, y w ∂law P) :
    ∀ B, MeasurableSet[sigma r] B →
      (∫ w in B, x w ∂law P) = ∫ w in B, y w ∂law P := by
  have he' : (∫ w, x w ∂law P) = ∫ w, y w ∂law P := by
    simpa using he (fun _ => univ) (fun _ => MeasurableSet.univ)
  have hp : IsPiSystem (ringSets r) := fun _ h _ k _ => (ring_sets r).inter_mem h k
  intro B hB
  induction B,hB using MeasurableSpace.induction_on_inter (show sigma r = _ from rfl) hp with
  | empty => simp
  | basic D hd => obtain ⟨A,hA,rfl⟩ := hd; exact he A hA
  | compl D hd ih => rw [setIntegral_compl (sigma_mono hr _ hd) hx,
      setIntegral_compl (sigma_mono hr _ hd) hy,ih,he']
  | iUnion D hd hm ih =>
    have hm' : ∀ i, MeasurableSet (D i) := fun i => sigma_mono hr _ (hm i)
    rw [← (hasSum_integral_iUnion hm' hd hx.integrableOn).tsum_eq,
      ← (hasSum_integral_iUnion hm' hd hy.integrableOn).tsum_eq]
    exact tsum_congr ih

theorem set_transfer (hr : r ≤ m) (u : UI P X) (v : UI P Y)
    (h : Tracks P X x) (k : Tracks P Y y) (hx : Measurable x) (hy : Measurable y)
    (he : ∀ n A, MeasurableSet[r] A →
      (∫ ω in A, X n ω ∂P) = ∫ ω in A, Y n ω ∂P) :
    ∀ B, MeasurableSet[sigma r] B →
      (∫ w in B, x w ∂law P) = ∫ w in B, y w ∂law P := by
  refine cond_ext hr (u.st_int h hx) (v.st_int k hy) fun A hA => ?_
  have hm := fun n => hr _ (hA n)
  exact tendsto_nhds_unique_of_eventuallyEq (u.set_limit h hx hm) (v.set_limit k hy hm)
    (Eventually.of_forall fun n => he n _ (hA n))

end StableHeat.Loeb

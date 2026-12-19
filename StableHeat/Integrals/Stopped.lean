import StableHeat.Integrals.Locality
import StableHeat.Integrals.Sides
import StableHeat.Paper.Mass

/-!
# Integral at the stopping times from the cumulative mass bound

The stopped integral is integrable. At rational times before the stop,
it agrees with the conditional expectation of its terminal value.
-/
noncomputable section
namespace StableHeat.Paper
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat Cross
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {X : Path Ω} {u : Density Ω} {N : Noise a P ℱ} {μ : State}
  {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ} {I : ℝ → Ω → ℝ}

variable [IsProbabilityMeasure P]

def HasValues (N : Noise a P ℱ) (u : Density Ω) (f : ℝ → ℝ) (I : ℝ → Ω → ℝ) :=
  ∀ t ≥ 0, LocalIntegral N 0 t (source a u f 0 t) (I t)

theorem Process.stopped_value (h : Process P ℱ μ X u) (N : Noise a P ℱ)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Test f) (hl : Localization P ℱ X τ) (n : ℕ)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    ∃ Y, LocalIntegral N s t (integrand a u f (τ n) s t) Y ∧ Integrable Y P ∧
      ∀ A, MeasurableSet[ℱ s] A → (∫ w in A, Y w ∂P) = 0 := by
  have hk := stopped_known s t a h.predictable hf.meas (hl.stopping n)
  have hi := h.stopped_integrable ha hs t hf hl n
  have hm := hk.meas
  have hu : ∀ w p, p.1 ∉ Ioc s t → integrand a u f (τ n) s t w p = 0 := by
    intro w p hp
    have he : p.1 ∉ Ioc (min s (τ n w)) (min t (τ n w)) := by
      intro hp'
      rcases min_lt_iff.mp hp'.1 with h'|h'
      · exact hp ⟨h',hp'.2.trans (min_le_left ..)⟩
      exact h'.not_ge (hp'.2.trans (min_le_right ..))
    exact ite_eq_right he
  obtain ⟨Y,hy,_⟩ := hk.compensated N hs ht (hi.prod_right_ae.mono (fun w hw =>
    (smallLarge_int (hm.comp measurable_prodMk_left)).mpr hw)) hu
  have hY := hy.toLocal.signed (b := False) hs ht hk hi hu (fun e => e.elim)
  exact ⟨Y,hy.toLocal,hY.centered⟩

omit m in
lemma stopped_join (a u f) (σ : Ω → ℝ) (w : Ω) (p : Mark) (hs : 0 ≤ s) (ht : s ≤ t) :
    integrand a u f σ 0 s w p + integrand a u f σ s t w p =
    integrand a u f σ 0 t w p := by
  exact source_join a u f w p (min_le_min_right (σ w) hs) (min_le_min_right (σ w) ht)

theorem HasValues.compare (hi : HasValues N u f I) (h : Process P ℱ μ X u)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Test f) (hl : Localization P ℱ X τ) (n : ℕ)
    {Y : Ω → ℝ} (hy : LocalIntegral N 0 n (integrand a u f (τ n) 0 n) Y)
    (hY : Integrable Y P) (hs : 0 ≤ s) (ht : s ≤ n) :
    ∀ᵐ w ∂P, s ≤ τ n w → I s w = P[Y | ℱ s] w := by
  obtain ⟨V,hv,hV,_⟩ := h.stopped_value N ha hf hl n le_rfl hs
  obtain ⟨W,hw,hW,hc⟩ := h.stopped_value N ha hf hl n hs ht
  have ha' := hv.join hw le_rfl hs ht
  simp_rw [stopped_join a u f (τ n) _ _ hs ht] at ha'
  have he := hy.unique ha' (hs.trans ht)
  have hcond : V =ᵐ[P] P[Y | ℱ s] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hY (fun _ _ _ => hV.integrableOn) _
      (hv.adapted hs).aestronglyMeasurable
    intro A hA _
    rw [integral_congr_ae (ae_restrict_of_ae he),integral_add hV.integrableOn hW.integrableOn,
      hc A hA,add_zero]
  have hloc := (hi s hs).on_event hv hs (measurableSet_le measurable_const
    (stop_meas (hl.stopping n)) (f := fun _ => s)) (fun w hh => by
      change s ≤ τ n w at hh
      funext p
      simp only [integrand,min_eq_left hh,min_eq_left (hl.bounds n w).1,source,shape,
        panel,Dynkin.root])
  filter_upwards [hloc,hcond] with w hw' h' hh
  exact (hw' hh).trans h'

end StableHeat.Paper

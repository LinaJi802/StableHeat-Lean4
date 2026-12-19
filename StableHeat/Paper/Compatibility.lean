import StableHeat.Paper.Continuity

/-! Uniqueness and agreement with the L¹ construction when the expected modular is finite. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology Function Joint
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r ε : ℝ} {F G H : Field Ω} {b : Prop} {N : Noise a P ℱ}
  {X Y V W : Ω → ℝ} {Z U : ℕ → Ω → ℝ} {D E : ℕ → Field Ω}
variable [IsProbabilityMeasure P]

lemma LocalIntegral.unique (h : LocalIntegral N s t F X) (g : LocalIntegral N s t F Y)
    (ht : s ≤ t) : X =ᵐ[P] Y := by
  obtain ⟨_,_,_,hd,hc,hx⟩ := h.approx
  obtain ⟨_,_,_,he,hg,hy⟩ := g.approx
  obtain ⟨_,hk,hk'⟩ := Elementary.close hd he ht hc hg h.field hx
  filter_upwards [hk',hy] with w hu hv
  exact tendsto_nhds_unique hu (hv.comp hk)

theorem ProbIntegral.unique (h : ProbIntegral N s t F X) (g : ProbIntegral N s t F Y)
    (ht : s ≤ t) : X =ᵐ[P] Y :=
  h.toLocal.unique g.toLocal ht

lemma pathwise_charge (hm : Measurable (uncurry F))
    (hi : Integrable (fun q => toll (uncurry F q)) (P.prod (intensity a)))
    (hg : ∀ n, Measurable (uncurry (D n)))
    (hb : ∀ n, gap (P.prod (intensity a)) (uncurry F) (uncurry (D n)) ≤ dime n) :
    (∀ᵐ w ∂P, Tendsto (fun n => charge a (D n) F w) atTop (𝓝 0)) ∧
    (∀ᵐ q ∂P.prod (intensity a), Tendsto (fun n => D n q.1 q.2) atTop (𝓝 (F q.1 q.2))) ∧
    ∃ B, Integrable B (P.prod (intensity a)) ∧
      ∀ n, ∀ᵐ q ∂P.prod (intensity a), toll (D n q.1 q.2) ≤ B q := by
  have hh := gap_series hm hi hg hb
  refine ⟨?_,hh⟩
  obtain ⟨B,hB,he⟩ := hh.2
  filter_upwards [hB.prod_right_ae,hi.prod_right_ae,Measure.ae_ae_of_ae_prod hh.1,
    Measure.ae_ae_of_ae_prod (ae_all_iff.mpr he)] with w h₁ h₂ h₃ h₄
  have hu := toll_convergence (u := fun n => D n w) (f := F w)
    (fun n => (hg n).comp measurable_prodMk_left) h₁ (fun n => h₄.mono fun _ hj => hj n)
    h₃ (g := F w) (hm.comp measurable_prodMk_left) h₂
  simpa only [charge,sub_self,toll,abs_zero,κ_zero,integral_zero] using hu

lemma LocalIntegral.signed (h : LocalIntegral N s t F X)
    (hs : 0 ≤ s) (ht : s ≤ t) (hm : Known ℱ F)
    (hi : Integrable (fun q => toll (uncurry F q)) (P.prod (intensity a)))
    (hu : ∀ w p, p.1 ∉ Ioc s t → F w p = 0)
    (hp : b → ∀ᵐ q ∂P.prod (intensity a), 0 ≤ F q.1 q.2) :
    IsIntegral N b s t F X := by
  choose ε he hd using fun n => small_real (dime_pos n)
  choose G hg hp' hc using fun n => hm.signed hs ht hi hu hp (he n)
  choose Y V hy using fun n => (hg n).realize_sign N (hp' n)
  obtain ⟨h₁,h₂,B,hB,hb⟩ := pathwise_charge (D := G) hm.meas hi
    (fun n => (hg n).measurable) (fun n => (hc n).cap.trans (hd n))
  obtain ⟨_,_,_,hz,hg',hx⟩ := h.approx
  obtain ⟨k,hk,hk'⟩ := Elementary.close hz hy ht hg' h₁ h.field hx
  exact Graph.closed (H := G ∘ k) (Z := Y ∘ k) (B := B)
    ⟨fun _ => (hy _).integral,hm.meas,fun _ => (hg _).measurable,hB,
      fun _ => hb _,h₂.mono fun _ hw => hw.comp hk,hk'⟩ ht

theorem probIntegral_iff (hs : 0 ≤ s) (ht : s ≤ t) (hm : Known ℱ F)
    (hi : Integrable (fun q => toll (uncurry F q)) (P.prod (intensity a)))
    (hu : ∀ w p, p.1 ∉ Ioc s t → F w p = 0)
    (hp : b → ∀ᵐ q ∂P.prod (intensity a), 0 ≤ F q.1 q.2) :
    ProbIntegral N s t F X ↔ IsIntegral N b s t F X :=
  ⟨fun h => h.toLocal.signed hs ht hm hi hu hp,
    fun h => (h.localIntegral hm.meas).prob ht⟩

end StableHeat.Poisson


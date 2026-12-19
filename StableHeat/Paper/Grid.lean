import StableHeat.Paper.Mass

/-! Stopping the equation stated only from time zero. The upper grid retains jumps at the stopping time. -/
noncomputable section
namespace StableHeat.Paper
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r C : ℝ} {X Y : Path Ω} {u v : Density Ω} {N : Noise a P ℱ} {μ : State}
  {σ : Ω → ℝ} {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ}
variable [IsProbabilityMeasure P]

def FromZero (N : Noise a P ℱ) (X : Path Ω) (u : Density Ω) (f : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, LocalIntegral N 0 t (source a u f 0 t) (output X f 0 t)

def FromZeroTo (N : Noise a P ℱ) (X : Path Ω) (u : Density Ω) (f : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ t ≥ 0, t ≤ B → LocalIntegral N 0 t (source a u f 0 t) (output X f 0 t)

variable {B : ℝ}

lemma FromZeroTo.increment (h : FromZeroTo N X u f B) (hf : Test f)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun r => X (max r 0) w)) (hs : 0 ≤ s) (ht : s ≤ t)
    (hB : t ≤ B) :
    LocalIntegral N s t (source a u f s t) (output X f s t) := by
  have he := ((h t (hs.trans ht) hB).add ((h s hs (ht.trans hB)).extend ht).neg)
  have heq : (fun w p => source a u f 0 t w p + -source a u f 0 s w p) =
      source a u f s t := by
    ext w p
    rw [← source_join _ _ _ w p hs ht]
    ring
  rw [heq] at he
  apply (he.tail le_rfl hs ht (fun w p hp => by
    simp [source,shape,not_lt.mpr hp])).congr
  filter_upwards [hc] with w hw
  rw [← output_join _ hf hw le_rfl hs ht]
  ring

lemma FromZeroTo.grid (h : FromZeroTo N X u f B) (hf : Test f)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun r => X (max r 0) w))
    (hσ : IsStoppingTime ℱ (fun w => (σ w : WithTop ℝ))) (n : ℕ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hB : t ≤ B) :
    LocalIntegral N s t (upperField a u f σ n s t) (upperOutput X f σ n s t) := by
  classical
  induction n generalizing s t with
  | zero =>
    let D := {w | σ w ≤ s}
    have hh := LocalIntegral.branch D (stop_le hσ s) (LocalIntegral.zero N s t)
      (h.increment hf hc hs hst hB)
    convert hh using 1
    · ext w : 1
      by_cases hw : σ w ≤ s <;> simp [upperField,upperTime,D,hw]
    · ext w
      by_cases hw : σ w ≤ s <;> simp [upperOutput,upperTime,D,hw]
  | succ n ih =>
    have h₁ : s ≤ (s+t)/2 := by linarith
    have h₂ : (s+t)/2 ≤ t := by linarith
    have hh := (ih hs h₁ (h₂.trans hB)).join (ih (hs.trans h₁) h₂ hB) hs h₁ h₂
    have he : (fun w p => upperField a u f σ n s ((s+t)/2) w p +
        upperField a u f σ n ((s+t)/2) t w p) = upperField a u f σ (n+1) s t := by
      ext w p
      unfold upperField
      rw [(upper_split n hst _).1,(upper_split n hst _).2]
      exact split_source _ _ _ _ _ h₁
    rw [he] at hh
    apply hh.congr
    filter_upwards [hc] with w hw
    unfold upperOutput
    rw [(upper_split n hst _).1,(upper_split n hst _).2]
    exact split_output hf hw hs h₁ _

lemma FromZeroTo.stopped (h : FromZeroTo N X u f B) (hf : Test f) (H : ProcessOn P ℱ μ X u B)
    (ha : a ∈ Ioo (1:ℝ) 2) (hl : Localization P ℱ X τ) (n : ℕ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hB : t ≤ B) :
    IsIntegral N (∀ x, 0 ≤ f x) s t (integrand a u f (τ n) s t) (innovation X f (τ n) s t) := by
  have hm := stopped_known s t a H.predictable hf.meas (hl.stopping n)
  have hi := H.stopped_integrable ha hs hB hf hl n
  suffices hh : LocalIntegral N s t (integrand a u f (τ n) s t)
      (innovation X f (τ n) s t) from
    hh.signed hs ht hm hi (stopped_time _ _ _ _ _ _) (fun hp => stopped_pos _ _ _ H.nonneg hp _)
  refine LocalIntegral.dominated ht (fun j => h.grid hf H.cadlag (hl.stopping n) j hs ht hB)
    ⟨hm.meas,hi.prod_right_ae⟩ ?_
    (ae_of_all _ fun w => ae_of_all _ fun p => upper_field_limit _ _ _ ht _ _ _) ?_
  · filter_upwards [(H.finite ha hs hB hf).finite] with w hw
    refine ⟨_,hw,fun j => ae_of_all _ fun p => ?_⟩
    rw [upper_mask _ _ _ _ _ ht]
    split
    · exact le_rfl
    · simpa only [toll,abs_zero,κ_zero] using toll_nn (source a u f s t w p)
  · filter_upwards [H.cadlag] with w hw
    have hc : ∀ w' : Ω, IsCadlag (fun r => (fun r (_ : Ω) => X r w) (max r 0) w') := fun _ => hw
    exact upper_output_limit (X := fun r (_ : Ω) => X r w) hc hf hs ht (τ n) w

lemma FromZero.stopped (h : FromZero N X u f) (hf : Test f) (H : Process P ℱ μ X u)
    (ha : a ∈ Ioo (1:ℝ) 2) (hl : Localization P ℱ X τ) (n : ℕ) (hs : 0 ≤ s) (ht : s ≤ t) :
    IsIntegral N (∀ x, 0 ≤ f x) s t (integrand a u f (τ n) s t) (innovation X f (τ n) s t) :=
  FromZeroTo.stopped (B := t) (fun r hr _ => h r hr) hf (H.restrict t) ha hl n hs ht le_rfl

/-- Localization of a finite-horizon weak equation. -/
theorem ProcessOn.segment (H : ProcessOn P ℱ μ X u B) (ha : a ∈ Ioo (1:ℝ) 2)
    (he : ∀ f, Test f → FromZeroTo N X u f B) : Segment N μ X u B := by
  let _ := N.complete
  obtain ⟨τ,hτ⟩ := H.localization
  exact ⟨H.adapted,H.cadlag,H.initial,H.nonneg,H.predictable,H.represents,τ,hτ,
    fun n f hf _ hs _ ht hB => (he f hf).stopped hf H ha hτ n hs ht hB⟩

end StableHeat.Paper

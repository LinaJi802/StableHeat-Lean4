import StableHeat.Cross.Geometric

/-! Two different one-sided cluster values would force arbitrarily many upcrossings. -/
noncomputable section
namespace StableHeat.Cross
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {D : Set ℝ} {E C : ℝ → Set Ω} {A : Set Ω} {s t u v a b : ℝ}
  {g : Ω → ℝ} {Y : ℝ → Ω → ℝ}


variable {w : Ω} {l : Filter ℝ}

def Side (l : Filter ℝ) (t : ℝ) : Prop :=
  l ≤ 𝓝 t ∧ ((∀ᶠ r in l, r < t) ∨ (∀ᶠ r in l, t < r))

omit m in
lemma oscillate (hs : Side l t) (hd : ∀ᶠ r in l, r ∈ D ∧ 0 ≤ r)
    (hl : ∃ᶠ r in l, Y r w ≤ a) (hu : ∃ᶠ r in l, b ≤ Y r w) :
    ∀ n, w ∈ cycles D Y a b n 0 := by
  rcases hs with ⟨ht,he|he⟩
  · have hr : ∀ n, ∀ r < t, w ∈ cycles D Y a b n r := by
      intro n
      induction n with
      | zero => exact fun _ _ => mem_univ _
      | succ n ih =>
        intro r hr
        obtain ⟨x,hx,⟨hD,hx0⟩,hx',hx''⟩ := (hl.and_eventually (hd.and
          (he.and (ht (lt_mem_nhds hr))))).exists
        obtain ⟨z,hz,⟨hD',_⟩,hz',hz''⟩ := (hu.and_eventually (hd.and
          (he.and (ht (lt_mem_nhds hx'))))).exists
        exact ⟨x,hD,le_of_lt hx'',hx,z,hD',le_of_lt hz'',hz,ih _ hz'⟩
    obtain ⟨x,_,⟨_,h⟩,h'⟩ := (hl.and_eventually (hd.and he)).exists
    exact fun n => hr n 0 (h.trans_lt h')
  · have hr : ∀ n, ∃ r > t, 0 ≤ r ∧ w ∈ cycles D Y a b n r := by
      intro n
      induction n with
      | zero => exact ⟨|t|+1,by linarith [le_abs_self t],by positivity,mem_univ _⟩
      | succ n ih =>
        obtain ⟨r,hr,_,hr'⟩ := ih
        obtain ⟨z,hz,⟨hD',_⟩,hz',hz''⟩ := (hu.and_eventually (hd.and
          (he.and (ht (gt_mem_nhds hr))))).exists
        obtain ⟨x,hx,⟨hD,hx0⟩,hx',hx''⟩ := (hl.and_eventually (hd.and
          (he.and (ht (gt_mem_nhds hz'))))).exists
        exact ⟨x,hx',hx0,x,hD,le_rfl,hx,z,hD',le_of_lt hx'',hz,cycles_anti _ _ _ _ n (le_of_lt hz'') hr'⟩
    intro n
    obtain ⟨r,_,h₀,h⟩ := hr n
    exact cycles_anti _ _ _ _ n h₀ h

def UniqueCluster (D : Set ℝ) (Z : ℝ → ℝ) : Prop :=
  ∀ l t, Side l t → (∀ᶠ r in l, r ∈ D ∧ 0 ≤ r) →
    ∀ u v, 0 ≤ u → MapClusterPt u l Z → MapClusterPt v l Z → v ≤ u

lemma Fair.cluster (h : Fair P ℱ D Y g) :
    ∀ᵐ w ∂P, UniqueCluster D (fun r => Y r w) := by
  filter_upwards [h.rational 0] with w hw l t hs hd u v hu h₁ h₂
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn h
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn ha'
  exact hw a b (hu.trans_lt ha) hb (oscillate hs hd
    (h₁.frequently (p := fun x => x ≤ (a:ℝ)) (ge_mem_nhds ha))
    (h₂.frequently (p := fun x => (b:ℝ) ≤ x) (le_mem_nhds hb')))

end StableHeat.Cross

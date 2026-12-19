import StableHeat.Variation.Paths

/-! The cross variation goes to zero in mean without second moment assumptions on either process. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

variable {B D R K δ u v : ℝ} {F G : ℝ → World → ℝ}

variable {Y Z : ℝ → ℝ} {W₁ W₂ : Finset ℝ} {n l : ℕ}

variable {α₁ α₂ α₃ α₄ : State} {U₁ U₂ : State × State}


lemma different_moments (h : ∀ y, f y*g y = 0) (h₁ : Good a d μ ω) (h₂ : Good a d ν ω) (T) :
    Disjoint (h₁.moments f T) (h₂.moments g T) := by
  refine Finset.disjoint_left.mpr fun r hr ht => ?_
  obtain ⟨p,hp,hp',hf,hpr⟩ := h₁.instant hr
  obtain ⟨q,hq,_,hg,hqr⟩ := h₂.instant ht
  have he := Selection.distinct_time hp hq hp' (hpr.trans hqr.symm)
  subst q
  exact (mul_ne_zero hf hg) (h _)

def track (a d : ℝ) (u : State × State) (f : ℝ → ℝ) (ω : World) (t : ℝ) :=
  tested a d u.1 u.2 f t ω
def buffer (a d : ℝ) (u : State × State) (T L : ℝ) (ω : World) :=
  reserve a d u.1 T L ω + reserve a d u.2 T L ω
def bracket (a d : ℝ) (u v : State × State) (f g : ℝ → ℝ) (T K : ℝ) (n : ℕ) (ω : World) :=
  crossSum T K (track a d u f ω) (track a d v g ω) n

lemma buffer_int (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (u) (ht : 0 ≤ T) (L) :
    Integrable (buffer a d u T L) (base a) :=
  (reserve_int ha hd _ ht _).add (reserve_int ha hd _ ht _)

lemma mtrack (a d u) (hf : BB f) (t) : Measurable (fun ω => track a d u f ω t) :=
  (read_tested _ _ _ _ hf t).mono ((flow a).le _) le_rfl
lemma mshake (a d u) (hf : BB f) (K s t) : Measurable (fun ω => shake K (track a d u f ω) s t) := by
  have hm := mtrack a d u hf
  unfold shake cap; fun_prop
lemma mbracket (a d u v) (hf : BB f) (hg : BB g) (T K n) :
    Measurable (bracket a d u v f g T K n) :=
  Finset.measurable_fun_sum (Finset.range (n+1)) fun j _ =>
    (mshake a d u hf K (tick T n j) (tick T n (j+1))).mul
      (mshake a d v hg K (tick T n j) (tick T n (j+1)))

lemma paired_pace (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (u v) (hf : Mask f L) (hg : Mask g L)
    (h : ∀ y, f y*g y = 0) (ht : 0 ≤ T) :
    ∀ᵐ ω ∂base a, ∃ S S', Paced T (buffer a d u T L ω) (track a d u f ω) S ∧
      Paced T (buffer a d v T L ω) (track a d v g ω) S' ∧ Disjoint S S' := by
  have he μ := (good ha hd μ).and (income_aware ha hd μ ht 1).compensation.1
  filter_upwards [he u.1,he u.2,he v.1,he v.2] with ω h₁ h₂ h₃ h₄
  refine ⟨_,_,(h₁.1.paced ha hd hf h₁.2).sub (h₂.1.paced ha hd hf h₂.2),
    (h₃.1.paced ha hd hg h₃.2).sub (h₄.1.paced ha hd hg h₄.2),?_⟩
  rw [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
  exact ⟨⟨different_moments h h₁.1 h₃.1 _,different_moments h h₁.1 h₄.1 _⟩,
    ⟨different_moments h h₂.1 h₃.1 _,different_moments h h₂.1 h₄.1 _⟩⟩

lemma bracket_limit (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (u v) (hf : Mask f L) (hg : Mask g L)
    (h : ∀ y, f y*g y = 0) (ht : 0 ≤ T) (hK : 0 ≤ K) :
    Tendsto (fun n => ∫ ω, bracket a d u v f g T K n ω ∂base a) atTop (𝓝 0) := by
  have hh := paired_pace ha hd u v hf hg h ht
  rw [← integral_zero (μ := base a) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (mbracket _ _ _ _ hf.reg.bb hg.reg.bb _ _ _).aestronglyMeasurable)
    ((buffer_int ha hd u ht L).mul_const K) ?_ ?_
  · intro n
    filter_upwards [hh] with ω hw
    obtain ⟨_,_,hy,_⟩ := hw
    rw [Real.norm_eq_abs,bracket,abs_of_nonneg (cross_nn ..)]
    exact hy.bound ht hK _ _
  filter_upwards [hh] with ω hw
  obtain ⟨_,_,hy,hz,hS⟩ := hw
  exact hy.cross hz ht hS K

end StableHeat.Cut


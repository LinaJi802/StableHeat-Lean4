import StableHeat.Variation.Limit

/-! A one-step estimate for a localized, bounded spatial test conditional on the whole past. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

variable {B D R K δ : ℝ} {F G : ℝ → World → ℝ}

variable {Y Z : ℝ → ℝ} {W₁ W₂ : Finset ℝ} {n l : ℕ}

variable {u v : State × State} {E : Set World}


abbrev States := State × State
def Ordered (u : States) := (u.2 : Measure ℝ) ≤ u.1
def net (u : States) := mass u.1 - mass u.2
def localTest (f : ℝ → ℝ) (u : States) := difference u.1 u.2 f
def evolve (a d : ℝ) (u : States) (t : ℝ) (ω : World) :=
  (state a d u.1 t ω,state a d u.2 t ω)
def clip (a d : ℝ) (u : States) (f : ℝ → ℝ) (K t : ℝ) (ω : World) :=
  cap K (track a d u f ω t)
def inside (f : ℝ → ℝ) (K : ℝ) (u : States) := net u ≤ K ∧ net u ≤ 2*localTest f u
lemma Ordered.nn (h : Ordered u) : 0 ≤ net u := sub_nonneg.mpr (Growth.mass_le h)
lemma Ordered.evolves (hu : Ordered u) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) :
    ∀ᵐ ω ∂base a, ∀ t, Ordered (evolve a d u t ω) :=
  (Joint.regularized ha hd u.2).order _ hu

lemma Ordered.mean (hu : Ordered u) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (ht : 0 ≤ t) :
    Budget (base a) (excess a d u.1 u.2 t) (net u) ∧
    (∫ ω, excess a d u.1 u.2 t ω ∂base a) = net u := by
  have h₁ := (mass_moment ha hd u.1 ht).int
  have h₂ := (mass_moment ha hd u.2 ht).int
  have he : (∫ ω, excess a d u.1 u.2 t ω ∂base a) = net u := by
    simp only [excess,capital]
    rw [integral_sub h₁ h₂,mass_mean ha hd _ ht,mass_mean ha hd _ ht,net]
  exact ⟨⟨(hu.evolves ha hd).mono (fun ω hw => (hw _).nn),h₁.sub h₂,he.le⟩,he⟩

lemma clip_past (a d u) (hf : BB f) (K t) :
    Measurable[flow a t] (clip a d u f K t) :=
  measurable_const.min (measurable_const.max (read_tested a d u.1 u.2 hf t))

lemma clip_bound (a d u f t ω) (hK : 0 ≤ K) : ‖clip a d u f K t ω‖ ≤ K := by
  rw [Real.norm_eq_abs,clip,abs_of_nonneg (cap_nn hK _)]
  exact cap_le ..

lemma clip_int (a d u) (hf : BB f) (hK : 0 ≤ K) (t) :
    Integrable (clip a d u f K t) (base a) :=
  Integrable.of_bound ((clip_past _ _ _ hf _ _).mono ((flow a).le _) le_rfl).aestronglyMeasurable
    K (ae_of_all _ fun _ => clip_bound _ _ _ _ _ _ hK)

lemma clip_product (a d u v) (hf : BB f) (hg : BB g) (hK : 0 ≤ K) (s t) :
    Integrable (fun ω => clip a d u f K s ω * clip a d v g K t ω) (base a) :=
  (clip_int a d v hg hK t).bdd_mul
    ((clip_past _ _ _ hf _ _).mono ((flow a).le _) le_rfl).aestronglyMeasurable
    (ae_of_all _ fun _ => clip_bound _ _ _ _ _ _ hK)

lemma clip_exact (hf : Mask f L) (ho : Ordered (evolve a d u t ω))
    (he : inside f K (evolve a d u t ω)) :
    clip a d u f K t ω = track a d u f ω t :=
  cap_mem ⟨(hf.mass ho).1,(hf.mass ho).2.trans he.1⟩

lemma clip_cond (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u) (hf : Mask f L)
    (hs : 0 ≤ s) (ht : s ≤ t) (hk : 0 ≤ K) :
    ∀ᵐ ω ∂base a, inside f K (evolve a d u s ω) →
    (base a)[clip a d u f K t | flow a s] ω ≤ (1+2*L*(t-s))*clip a d u f K s ω := by
  have hm := read_tested a d u.1 u.2 (hf.reg.bb.propagate (t-s)) s
  have hi := int_tested ha hd u.1 u.2 hf.reg.bb (hs.trans ht)
  have he := (ae_eq_condExp_of_forall_setIntegral_eq ((flow a).le s) hi
    (fun _ _ _ => (int_tested ha hd u.1 u.2 (hf.reg.bb.propagate (t-s)) hs).integrableOn)
    (fun _ hA _ => (heat_tested ha hd _ _ hf.reg.bb hs ht hA).symm)
    hm.aestronglyMeasurable).symm
  have hn := (hu.evolves ha hd).mono fun ω ho =>
    (show clip a d u f K t ω ≤ tested a d u.1 u.2 f t ω from cap_mono (hf.mass (ho _)).1 _)
  filter_upwards [condExp_mono (m := flow a s) (clip_int a d u hf.reg.bb hk t) hi hn,he,
    hu.evolves ha hd] with ω h h' ho hw
  refine h.trans (h'.trans_le ?_)
  rw [clip_exact hf (ho s) hw]
  refine (hf.transported (ho s) (sub_nonneg.mpr ht)).trans ?_
  have he' := mul_le_mul_of_nonneg_left hw.2 (mul_nonneg hf.pos (sub_nonneg.mpr ht))
  change localTest f (evolve a d u s ω) + L*(t-s)*net (evolve a d u s ω) ≤
    _ * localTest f (evolve a d u s ω)
  linarith only [he']

end StableHeat.Cut


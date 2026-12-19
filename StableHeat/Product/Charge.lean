import StableHeat.Product.Bound

/-! Charging a terminal event to the second mass on a short past interval. -/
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


lemma fair_net (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (u : States)
    (hs : 0 ≤ s) (hst : s ≤ t) (hA : MeasurableSet[flow a s] A) :
    (∫ ω in A, net (evolve a d u t ω) ∂base a) =
      ∫ ω in A, net (evolve a d u s ω) ∂base a := by
  simp only [net,evolve]
  rw [integral_sub (mass_moment ha hd _ (hs.trans hst)).int.integrableOn
    (mass_moment ha hd _ (hs.trans hst)).int.integrableOn,
    integral_sub (mass_moment ha hd _ hs).int.integrableOn
    (mass_moment ha hd _ hs).int.integrableOn,
    mass_set ha hd _ hs hst hA,mass_set ha hd _ hs hst hA]

lemma charge_net (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u)
    (ht : 0 ≤ t) (hA : MeasurableSet A) (hh : 0 ≤ h)
    (he : ∀ ω ∈ E, ω ∈ A ∧ h ≤ net (evolve a d u t ω)) :
    (base a).real E * h ≤ ∫ ω in A, net (evolve a d u t ω) ∂base a := by
  let F := A ∩ {ω | h ≤ net (evolve a d u t ω)}
  have hf : MeasurableSet F := hA.inter (measurableSet_le measurable_const
    (mexcess a d u.1 u.2 t))
  have hi : Budget (base a) (fun ω => net (evolve a d u t ω)) (net u) := (hu.mean ha hd ht).1
  refine (mul_le_mul_of_nonneg_right (measureReal_mono (show E ⊆ F from he)) hh).trans ?_
  rw [← smul_eq_mul,← setIntegral_const]
  exact (setIntegral_mono_on (integrable_const h) hi.int.integrableOn hf
    (fun _ hw => hw.2)).trans (setIntegral_mono_set hi.int.integrableOn
      (ae_restrict_of_ae hi.nn) (Eventually.of_forall inter_subset_left))

lemma terminal_net (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (he : ∀ ω ∈ E, h ≤ net (evolve a d u t ω)) :
    (base a).real E * h ≤ net u := by
  have hi := charge_net ha hd hu ht MeasurableSet.univ hh (E := E) (fun ω hw => ⟨trivial,he ω hw⟩)
  rw [Measure.restrict_univ] at hi
  exact hi.trans_eq (hu.mean ha hd ht).2

lemma net_product (hf : Mask f L) (hg : Mask g L) (_hk : 0 ≤ K) (hz : 0 ≤ z)
    (h₁ : Ordered (evolve a d u T ω)) (h₂ : Ordered (evolve a d v T ω))
    (h : ω ∈ safePair a d u v f g K T) (he : z ≤ net (evolve a d u T ω)) :
    z*net (evolve a d v T ω) ≤ 4*bond a d u v f g K T ω := by
  obtain ⟨hu,hv⟩ := safe_end h
  rw [bond,clip_exact hf h₁ hu,clip_exact hg h₂ hv]
  have hi := mul_le_mul (he.trans hu.2) hv.2 h₂.nn (hz.trans (he.trans hu.2))
  change _ ≤ 4*(localTest f (evolve a d u T ω)*localTest g (evolve a d v T ω))
  exact hi.trans_eq (by ring)

def alert (a d : ℝ) (u v : States) (f g : ℝ → ℝ) (K T z h t : ℝ) : Set World :=
  {ω | (ω ∈ safePair a d u v f g K T ∧ z ≤ net (evolve a d u T ω)) ∧
    h ≤ net (evolve a d v t ω)}

lemma alert_bound (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u) (hv : Ordered v)
    (hf : Mask f L) (hg : Mask g L) (hfg : ∀ y, f y*g y = 0) (hk : 0 ≤ K)
    (hT : 0 ≤ T) (ht : T ≤ t) (hz : 0 ≤ z) (hh : 0 ≤ h) :
    z * ((base a).real (alert a d u v f g K T z h t) * h) ≤
      4 * (exp (4*L*T)*(net u*net v)) := by
  let A := safePair a d u v f g K T ∩ {ω | z ≤ net (evolve a d u T ω)}
  have hA : MeasurableSet[flow a T] A :=
    (safe_past a d u v hf.reg.bb hg.reg.bb K hT).inter
      (measurableSet_le measurable_const (excess_meas ..))
  have hi := charge_net (E := alert a d u v f g K T z h t) ha hd hv (hT.trans ht)
    ((flow a).le _ _ hA) hh (fun _ hw => hw)
  rw [fair_net ha hd v hT ht hA] at hi
  refine (mul_le_mul_of_nonneg_left hi hz).trans ?_
  rw [← integral_const_mul]
  have hj := bond_int a d u v hf.reg.bb hg.reg.bb hk T
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (short_product ha hd hu hv hf hg hfg hk hT)
    (by norm_num : (0:ℝ) ≤ 4))
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set (s := A) (hj.const_mul (4:ℝ)).integrableOn
    (ae_of_all _ fun ω => mul_nonneg (by norm_num) (bond_nn _ _ _ _ _ _ _ _ hk))
    (Eventually.of_forall inter_subset_left))
  have hi' : Integrable (fun ω => net (evolve a d v T ω)) (base a) := (hv.mean ha hd hT).1.int
  refine integral_mono_ae (hi'.const_mul z).integrableOn (hj.const_mul _).integrableOn ?_
  filter_upwards [ae_restrict_mem ((flow a).le _ _ hA),ae_restrict_of_ae (hu.evolves ha hd),
    ae_restrict_of_ae (hv.evolves ha hd)] with ω he h₁ h₂
  exact net_product hf hg hk hz (h₁ _) (h₂ _) he.1 he.2

end StableHeat.Cut

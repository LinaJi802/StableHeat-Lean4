import checks.TiltedReadout

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

variable {A : Set Record} {D : Set (World × Coins)} {W : Set World} {V : Set Coins}
  {F₁ : World → Coins → Mark → Prop}

variable {S : Finset Mark}
open Cut (States net)

open Cut (evolve Good Ordered)
open Cut.Concentration (positive_time full_size full_pair full_order)

variable {φ : Snapshot → World → ℝ≥0∞} {ψ : Snapshot → ℝ≥0∞} {r : Snapshot}
local notation "Pₐ" => acceptedLaw U a d μ C K i
local notation "ℋ" => information U a d μ i
local notation "𝒲" => Prod.fst ∘ laterSample U a i

open Growth hiding base
variable {Y : ℝ → ℝ≥0∞} {V₀ : ℕ → ℝ → ℝ} {R : States}
local notation "Qₐ" => tiltedAccepted U a d μ C K i

theorem Conditions.integrate_readout (h : Conditions a d C K U)
    (hψ : Measurable ψ) (hm : Measurable (uncurry φ))
    {f : Outcome → ℝ≥0∞} {g : Snapshot → ℝ≥0∞}
    (he : ∀ᵐ v ∂Qₐ, f v = φ (ℋ v) (𝒲 v))
    (hg : ∀ r, Starts a d U r → (∫⁻ w, φ r w ∂fixedQ a d r) = g r) :
    (∫⁻ v, ψ (ℋ v) * f v ∂Qₐ) =
      ∫⁻ v, ψ (ℋ v) * g (ℋ v) ∂Pₐ := by
  have hk : Measurable (uncurry (fun r w => ψ r * φ r w)) :=
    (hψ.comp measurable_fst).mul hm
  refine Eq.trans ?_ ((tilt_conditional (φ := fun r w => ψ r * φ r w) (U := U) (C := C) (K := K)
    (d := d) (μ := μ) (i := i) h.ha hk).trans ?_)
  · refine lintegral_congr_ae ?_
    filter_upwards [he] with v hv
    exact congrArg (ψ (ℋ v) * ·) hv
  refine lintegral_congr_ae ?_
  filter_upwards [h.starts μ i] with v hv
  have hf : Measurable (φ (ℋ v)) := hm.comp (measurable_const.prodMk measurable_id')
  rw [lintegral_const_mul _ hf, hg _ hv]

/-- The heat identity at the random accepted center, integrated against
an arbitrary nonnegative test of the recorded history. No boundedness
of the spatial test and no normalization by a possibly zero probability. -/
theorem Conditions.accepted_heat (h : Conditions a d C K U) (ht : t ∈ Icc (0:ℝ) 1)
    (hψ : Measurable ψ) (hy : Measurable Y) :
    (∫⁻ v, ψ (ℋ v) * readMass Y (runPair a d t (ℋ v) (𝒲 v)) ∂Qₐ) =
      ∫⁻ v, ψ (ℋ v) * positiveHeat t Y (ℋ v).1.2.1 ∂Pₐ := by
  obtain ⟨V,hV⟩ := ascends hy
  let φ := fun r w => limitedRead V (runPair a d t r w)
  have hm : Measurable (uncurry φ) := (limited_meas hV).comp (runPair_meas a d t)
  refine h.integrate_readout (f := fun v => readMass Y (runPair a d t (ℋ v) (𝒲 v)))
    (g := fun r => positiveHeat t Y r.1.2.1) (φ := φ) hψ hm ?_ (fun r hh => hh.heat ht hy hV)
  filter_upwards [h.accepted_pair (μ := μ) (i := i) ht.1] with v hv
  exact read_limit hv.2.1 hv.2.2 hV

theorem Conditions.accepted_center (h : Conditions a d C K U) (ht : t ∈ Icc (0:ℝ) 1)
    (hψ : Measurable ψ) (hy : Measurable Y) :
    (∫⁻ v, ψ (ℋ v) * readMass Y (runPair a d t (ℋ v) (𝒲 v)) ∂Qₐ) =
      ∫⁻ v, ψ (ℋ v) * positiveHeat t Y (ℋ v).1.2.1 ∂Qₐ := by
  let f := fun r : Snapshot => ψ r * positiveHeat t Y r.1.2.1
  have hY : Measurable (fun z : Snapshot × ℝ => Y (z.1.1.2.1 + √t * z.2)) :=
    hy.comp (measurable_fst.fst.snd.fst.add (measurable_const.mul measurable_snd))
  have hm : Measurable f := hψ.mul (hY.lintegral_prod_right (ν := Form.m))
  refine (h.accepted_heat ht hψ hy).trans ?_
  have hg := congrArg (fun m => ∫⁻ r, f r ∂m) (h.unchanged_history μ i)
  rw [lintegral_map hm (information_meas ..),lintegral_map hm (information_meas ..)] at hg
  exact hg.symm

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.Conditions.accepted_heat
#print axioms StableHeat.Selection.Randomized.Conditions.accepted_center


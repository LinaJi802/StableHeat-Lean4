import checks.DiscountCenter

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {I : Type*} [i : MeasurableSpace I] {Λ : Measure I}
  {U V : I → ℝ → ℝ} {F G : I → ℝ}
variable {J W : I → ℝ → ℝ} {b l L M : ℝ} {event : I → Prop}
open Classical

lemma ReadOn.mul (h : ReadOn Λ U) (g : ReadOn Λ V) :
    ReadOn Λ (fun p x => U p x * V p x) := by
  obtain ⟨U',hm,he⟩ := h
  obtain ⟨V',hn,hf⟩ := g
  exact ⟨fun p x => U' p x * V' p x,hm.mul hn,(he.and hf).mono fun _ h x hx =>
    congrArg₂ (· * ·) (h.1 x hx) (h.2 x hx)⟩

lemma ReadOn.add (h : ReadOn Λ U) (g : ReadOn Λ V) :
    ReadOn Λ (fun p x => U p x + V p x) := by
  obtain ⟨U',hm,he⟩ := h
  obtain ⟨V',hn,hf⟩ := g
  exact ⟨fun p x => U' p x + V' p x,hm.add hn,(he.and hf).mono fun _ h x hx =>
    congrArg₂ (· + ·) (h.1 x hx) (h.2 x hx)⟩

lemma ReadOn.exp (h : ReadOn Λ U) : ReadOn Λ (fun p x => Real.exp (U p x)) := by
  obtain ⟨U',hm,he⟩ := h
  exact ⟨fun p x => Real.exp (U' p x),hm.exp,he.mono fun _ h x hx =>
    congrArg Real.exp (h x hx)⟩

lemma ReadOn.gate (h : ReadOn Λ U) (g : ReadOn Λ V) (ht : AEMeasurable F Λ)
    (hs : 0 ≤ u-L) (M : ℝ) :
    NullMeasurableSet {p | Sampling.gate L (F p) M (U p) (V p) u} Λ :=
  (nullMeasurableSet_lt (aemeasurable_const (b := u-L)) ht).inter
    ((nullMeasurableSet_le (h.eval aemeasurable_const (ae_of_all _ fun _ => hs))
      (aemeasurable_const (b := M))).inter
      (nullMeasurableSet_le (g.eval aemeasurable_const (ae_of_all _ fun _ => hs))
        (aemeasurable_const (b := M))))

lemma ReadOn.gated (h : ReadOn Λ U) (g : ReadOn Λ V) (ht : AEMeasurable F Λ)
    (hs : 0 ≤ s) (he : NullMeasurableSet {p | event p} Λ) :
    AEMeasurable (fun p => if event p then fluctuation s (F p) (U p) (V p) else 0) Λ := by
  have hf := (h.fluct g ht hs).indicator₀ he
  refine hf.congr (ae_of_all _ fun p => ?_)
  by_cases h : event p <;> simp [indicator,h]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.ReadOn.mul
#print axioms StableHeat.Growth.Sampling.Quadratic.ReadOn.gate
#print axioms StableHeat.Growth.Sampling.Quadratic.ReadOn.gated


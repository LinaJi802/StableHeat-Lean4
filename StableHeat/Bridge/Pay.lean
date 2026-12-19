import StableHeat.Bridge.Lift

/-! Compensated elementary integrals are read from the same limiting Poisson configuration. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}

variable {G H : Poisson.Field Space} {Y : ℕ → Poisson.Field World}


def settle (a : ℝ) (g : Mark → ℝ) (ω : World) :=
  (∫ p, g p ∂N ω) - ∫ p, g p ∂intensity a

def payment (a : ℝ) (G : Poisson.Field Space) (w : Space) :=
  settle a (G w) (proj a w)

lemma settle_meas {g : Mark → ℝ} (hg : Measurable g) (a) : Measurable (settle a g) :=
  (mreal measurable_id' (F := fun _ => g) (hg.comp measurable_snd)).sub measurable_const

lemma payment_meas (h : Plan a (stages a) t s G) : Measurable (payment a G) :=
  (mreal (proj_spec a).preserving.measurable h.measurable).sub (param_integral h.measurable)

lemma Matched.tracks (h : Matched a s t G Y) (hg : Plan a (stages a) t s G) :
    Tracks (base a) (fun n => centered a (Y n)) (payment a G) := by
  obtain ⟨D,hD,hd,he⟩ := hg.finite
  have hh : ∀ᵐ w ∂dist a, ∀ g ∈ D, Tendsto (fun n => settle a g (w.get n)) L
      (𝓝 (settle a g (proj a w))) := by
    refine (ae_ball_iff hD.countable).mpr fun g h => ?_
    exact (proj_spec a).tracks (settle_meas (hd g h).1 a)
  filter_upwards [hh,h.equal] with w hw hj
  refine (hw _ (he w)).congr' ?_
  filter_upwards [hj] with n hn
  change _ = settle a (Y n (w.get n)) (w.get n)
  rw [hn]

lemma elementary_pay {b : Prop} {Z V : Room a → ℝ}
    (h : Elementary (rain a) b t s (G ∘ back a) Z V) :
    Z =ᵐ[Q a] payment a G ∘ back a :=
  h.ordinary.mono fun _ hw => hw.2.2

end StableHeat.Joint


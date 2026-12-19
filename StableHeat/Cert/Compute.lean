/-!
# Integer program for Table 1 (Proposition 2.14)

This file uses only Lean's core. The interpretation in terms of real ODE
solutions is proved separately. All multiplications in a convolution are
added as integer products, followed by a single outward rounding.
-/
namespace StableHeat.Cert

def scale : Int := 10^76
def stride : Int := 2*10^74

structure I where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq, Inhabited

namespace I
def pt (x : Int) : I := ⟨x,x⟩
def zero := pt 0
def one := pt scale
def add (x y : I) : I := ⟨x.lo+y.lo,x.hi+y.hi⟩
def sub (x y : I) : I := ⟨x.lo-y.hi,x.hi-y.lo⟩
def twice (x : I) : I := ⟨2*x.lo,2*x.hi⟩
def raw (x y : I) : I :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  ⟨min (min a b) (min c d), max (max a b) (max c d)⟩
def quo (x : I) (n : Int) : I := ⟨x.lo/n,-((-x.hi)/n)⟩
def mul (x y : I) : I := (x.raw y).quo scale
def hull (x y : I) : I := ⟨min x.lo y.lo,max x.hi y.hi⟩
def fits (x y : I) : Bool := decide (y.lo < x.lo) && decide (x.hi < y.hi)
def enlarge (x : I) : I :=
  let d := (x.hi-x.lo)/8 + 10^40
  ⟨x.lo-d,x.hi+d⟩
def update (x y : I) : I := if x.fits y then y else (x.hull y).enlarge
def cap (x : I) : Bool := decide (-1000000*scale < x.lo) && decide (x.hi < 1000000*scale)
def sum (f : Nat → I) : Nat → I
  | 0 => zero
  | n+1 => (sum f n).add (f n)
def convolution (f g : Nat → I) (n : Nat) : I :=
  (sum (fun j => (f j).raw (g (n-j))) (n+1)).quo scale
def constant (x : I) (n : Nat) : I := if n == 0 then x else zero
def time (x : I) (n : Nat) : I := if n == 0 then x else if n == 1 then pt stride else zero
end I

structure Box where
  w : I
  u : I
  g : I
  v : I
  deriving Repr, DecidableEq, Inhabited

namespace Box
def get (d : Box) (i : Fin 4) := match i with
  | 0 => d.w | 1 => d.u | 2 => d.g | 3 => d.v
def map (f : I → I) (d : Box) : Box := ⟨f d.w, f d.u, f d.g, f d.v⟩
def zip (f : I → I → I) (x y : Box) : Box :=
  ⟨f x.w y.w,f x.u y.u,f x.g y.g,f x.v y.v⟩
def fits (x y : Box) : Bool :=
  x.w.fits y.w && x.u.fits y.u && x.g.fits y.g && x.v.fits y.v
def cap (x : Box) : Bool := x.w.cap && x.u.cap && x.g.cap && x.v.cap
def collect (z : Nat → Box) (m : Nat) : Box :=
  ⟨I.sum (fun j => (z j).w) m, I.sum (fun j => (z j).u) m,
   I.sum (fun j => (z j).g) m, I.sum (fun j => (z j).v) m⟩
def init (w : Int) : Box := ⟨I.pt w,I.zero,I.one,I.zero⟩
end Box

def aMinus := 191668358684080516 * (10: Int)^59
def aPlus := 191668358684080517 * (10: Int)^59
def wMinus := 7974490053875741658705 * (10: Int)^54
def wPlus := 79744900538757415204 * (10: Int)^56

def offset (a : Int) := I.one.sub ((I.pt (2*scale*scale)).quo (a-scale))

def rhsBox (a : Int) (x : I) (z : Nat → Box) (n : Nat) : Box :=
  let t := I.time x
  let w := fun j => (z j).w
  let u := fun j => (z j).u
  let g := fun j => (z j).g
  let v := fun j => (z j).v
  let b := I.pt (a-scale)
  let d := fun j => ((I.pt a).mul (w j)).sub (I.constant I.one j)
  ⟨b.mul (I.convolution (fun j => (u j).sub (t j)) w n),
    ((I.constant (offset a) n).add (w n).twice).add
      (I.convolution (fun j => (t j).sub (u j)) u n),
    v n,
    (I.convolution t v n).add (I.convolution d g n).twice⟩

def nextCoeff (a : Int) (x : I) (z : Nat → Box) (n : Nat) : Box :=
  (rhsBox a x z n).map (fun i => i.quo (50*((n:Int)+1)))

def lookup (xs : Array Box) (j : Nat) := xs[j]?.getD default
def coeffs (a : Int) (x : I) (d : Box) : Nat → Array Box
  | 0 => #[d]
  | n+1 =>
    let c := coeffs a x d n
    c.push (nextCoeff a x (lookup c) n)

def pointX (k : Nat) := I.pt (k * stride)
def slab (k : Nat) : I := ⟨k * stride, (k+1 : Int) * stride⟩

def nextBox (a : Int) (k : Nat) (y d : Box) (n : Nat := 33) : Box :=
  let c := coeffs a (pointX k) y n
  let r := coeffs a (slab k) d (n+1)
  Box.zip I.add (Box.collect (lookup c) (n+1)) (lookup r (n+1))

def imageBox (a : Int) (k : Nat) (y d : Box) : Box :=
  let stepBox := nextCoeff a (slab k) (fun _ => d) 0
  Box.zip I.add y (stepBox.map (I.hull I.zero))

def findBox (a : Int) (k : Nat) (y : Box) : Nat → Box → Box
  | 0,d => d
  | n+1,d =>
    let b := imageBox a k y d
    if b.fits d then d else findBox a k y n (Box.zip I.update b d)

def proposed (a : Int) (k : Nat) (y : Box) := findBox a k y 3 (y.map I.enlarge)

def ok (a : Int) (checkG : Bool) (k : Nat) (y d : Box) : Bool :=
  d.cap && (imageBox a k y d).fits d && (!checkG || decide (99988 * 10^71 < d.g.lo))

def run (a : Int) (checkG : Bool) (w : Int) : Nat → Option Box
  | 0 => some (Box.init w)
  | k+1 => do
    let y ← run a checkG w k
    let d := proposed a k y
    if ok a checkG k y d then some (nextBox a k y d) else none

def rounded (e : I) (l r : Int) : Bool :=
  decide (l*10^70 ≤ e.lo) && decide (e.hi ≤ r*10^70)

def lowerTest (b : Box) : Bool :=
  rounded b.u (-135979) (-135978) && rounded b.g 605868568 605868569 &&
    rounded b.v 4790308003 4790308004

def upperTest (b : Box) : Bool :=
  rounded b.u 6144829 6144830 && rounded b.g (-110234903) (-110234902) &&
    rounded b.v (-2146416345) (-2146416344)

def verifyLower : Bool := (run aMinus true wMinus 500).any lowerTest
def verifyUpper : Bool := (run aPlus false wPlus 500).any upperTest
end StableHeat.Cert

namespace StableHeat.Cert

/-- A small kernel-checkable goal per step. The provided endpoints have no
authority. The kernel recomputes the enclosures and compares all eight integers. -/
def checkStep (a : Int) (checkG : Bool) (k : Nat) (y z : Box) : Bool :=
  let d := proposed a k y
  ok a checkG k y d && decide (nextBox a k y d = z)

theorem run_step {a w : Int} {b : Bool} {k : Nat} {y z : Box}
    (h : run a b w k = some y) (q : checkStep a b k y z = true) :
    run a b w (k+1) = some z := by
  simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq] at q
  rw [run, h]
  simp [q.1,q.2]

end StableHeat.Cert

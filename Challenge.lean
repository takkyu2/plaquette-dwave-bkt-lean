module

public import Mathlib

/-!
# Repulsive Hubbard arrays with d-wave pairing

All traces use the electronic occupation basis. The creation operators use a fixed
order of spin orbitals. The empty particle-number selector means the full Fock trace.
A seam angle is the total pair angle, twice the single-electron angle.
-/

@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
namespace Plaquette.Spec
section
abbrev side (n : ℕ) := n + 4
abbrev Coord (n : ℕ) := ZMod (side n)
abbrev Site (n : ℕ) := Coord n × Coord n
abbrev Bond (n : ℕ) := Site n × Bool
abbrev Arc (n : ℕ) := Bond n × Bool
variable {n : ℕ}
def coord (i : Bool) (x : Site n) : Coord n := if i then x.2 else x.1
def step (i : Bool) : Site n := if i then (0, 1) else (1, 0)
def tip (e : Bond n) : Site n := e.1 + step e.2
def src (a : Arc n) : Site n := if a.2 then tip a.1 else a.1.1
def dst (a : Arc n) : Site n := if a.2 then a.1.1 else tip a.1
def cross (i : Bool) (a : Arc n) : ℤ :=
  if a.1.2 = i ∧ (coord i a.1.1).val + 1 = side n then
    if a.2 then -1 else 1
  else 0
def rad (z : Coord n) : ℕ := min z.val (side n - z.val)
def R (x : Site n) : ℕ := max (rad x.1) (rad x.2)
end
section
abbrev Fock (ι : Type) := Finset ι
abbrev Op (ι : Type) := Matrix (Fock ι) (Fock ι) ℝ
abbrev Sector (ι : Type) (k : Option ℕ) :=
  {s : Fock ι // k = none ∨ k = some s.card}
variable {ι : Type}
def order [Fintype ι] (i : ι) : ℕ := (Fintype.equivFin ι i).val
def signAt (o : ι → ℕ) (i : ι) (s : Fock ι) : ℝ := (-1 : ℝ) ^ (s.filter fun j => o j < o i).card
variable [DecidableEq ι]
def create (o : ι → ℕ) (i : ι) : Op ι := Matrix.of fun s t =>
  if i ∉ t ∧ s = insert i t then signAt o i t else 0
def number (i : ι) : Op ι := diagonal fun s => if i ∈ s then (1 : ℝ) else 0
def block (k : Option ℕ) (A : Op ι) : Matrix (Sector ι k) (Sector ι k) ℝ :=
  A.submatrix Subtype.val Subtype.val
variable [Fintype ι]
def hop (o : ι → ℕ) (i j : ι) : Op ι := create o i * (create o j)ᵀ
def Z (k : Option ℕ) (H : Op ι) (β : ℝ) : ℝ := (NormedSpace.exp ((-β) • block k H)).trace
def thermal (k : Option ℕ) (H : Op ι) (β : ℝ) (A : Op ι) : ℝ :=
  (NormedSpace.exp ((-β) • block k H) * block k A).trace / Z k H β
def valid (ι : Type) [Fintype ι] (k : Option ℕ) : Prop := ∀ m, k = some m → m ≤ Fintype.card ι
/-- False and true denote up and down. The four vertices are numbered counterclockwise
starting at the lower left corner. -/
def singlet (o : ι → ℕ) (v w : Bool → ι) : Op ι :=
  create o (v false) * create o (w true) + create o (w false) * create o (v true)
def D (o : ι → ℕ) (u : Fin 4 → Bool → ι) : Op ι :=
  (1/8 : ℝ) • ∑ i : Fin 4, ((-1 : ℝ)^i.val) • singlet o (u i) (u (i+1))
end
section
abbrev Link (P : Type) := P × P × ℝ
structure Cell (P I E : Type) where
  U : ℝ
  potential : P → ℝ
  inner : I → Link P
  outer : Bool → E → Link P
abbrev Mode (n : ℕ) (P : Type) := Site n × P × Bool
variable {P I E : Type} {n : ℕ} [Fintype P] [DecidableEq P]
def siteTerm (U V : ℝ) (x : Site n) (j : P) : Op (Mode n P) :=
  let u := number (x,j,false)
  let d := number (x,j,true)
  U • (u*d) + V • (u+d)
def move (x y : Site n) (l : Link P) : Op (Mode n P) :=
  (-l.2.2) • ∑ s : Bool, hop order (y,l.2.1,s) (x,l.1,s)
def both {ι : Type} (A : Op ι) : Op ι := A + Aᵀ
variable [Fintype I] [Fintype E] (c : Cell P I E)
def onsite (x : Site n) : Op (Mode n P) :=
  (∑ j, siteTerm c.U (c.potential j) x j) + ∑ i, both (move x x (c.inner i))
def transfer (e : Bond n) : Op (Mode n P) := ∑ j, move e.1 (tip e) (c.outer e.2 j)
def H (n : ℕ) : Op (Mode n P) := (∑ x : Site n, onsite c x) + ∑ e : Bond n, both (transfer c e)
def pair (u : Fin 4 → P) (x : Site n) : Op (Mode n P) := D order (fun i b => (x,u i,b))
def observable (u w : Fin 4 → P) (x y : Site n) : Op (Mode n P) := pair u x * (pair w y)ᵀ
def corr (k : Option ℕ) (β : ℝ) (u w : Fin 4 → P) (x y : Site n) : ℝ :=
  thermal k (H c n) β (observable u w x y)
end
/- In a cell there are 1+2r decorated nodes, each with two sets of m+1 copies. -/
abbrev Bead (r : ℕ) := Option (Bool × Fin r)
abbrev Copy (m : ℕ) := Bool × ZMod (m+1)
def nodeAlong {r : ℕ} (a : Bool) : Fin (r+1) → Bead r := Fin.cases none (fun i => some (a,i))
def wallAlong (r : ℕ) (a : Bool) : Bead r := nodeAlong a (Fin.last r)
namespace Square
abbrev Orb (r m : ℕ) := Bead r × Copy m × Fin 4
abbrev Channel (m q : ℕ) := Copy m × Bool × Fin q × Fin 4
abbrev Inside (r m q : ℕ) :=
  (Bead r × Copy m × (Fin 4 ⊕ Fin 2)) ⊕
  (Bead r × ZMod (m+1) × ZMod (m+1) × Fin 4) ⊕ (Bool × Fin r × Channel m q)
variable {r m q : ℕ}
def face (d : ℝ) (z : Bead r) (a : Copy m) : Fin 4 ⊕ Fin 2 → Link (Orb r m)
  | .inl j => ((z,a,j), (z,a,j+1), 1)
  | .inr j => ((z,a,⟨j.val,Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right 2 2)⟩), (z,a,⟨j.val+2,Nat.add_lt_add_right j.isLt 2⟩), d)
def offset (m : ℕ) (s : Bool) (i : Fin q) : ZMod (m+1) :=
  if s then ((i.val+1 : ℕ) : ZMod (m+1)) else -((i.val+1 : ℕ) : ZMod (m+1))
def mate (a : Copy m) (s : Bool) (i : Fin q) : Copy m := (!a.1, a.2 + offset m s i)
def wire (t : ℝ) (z z' : Bead r) (e : Channel m q) : Link (Orb r m) :=
  let (a,s,i,j) := e
  ((z,a,j), (z',mate a s i,j), t)
def weak (m : ℕ) (g : ℝ) : ℝ := g * Real.sqrt (1 / ((m:ℝ)+1))
def inside (d g lam : ℝ) : Inside r m q → Link (Orb r m)
  | .inl (z,a,j) => face d z a j
  | .inr (.inl (z,i,j,v)) => ((z,(false,i),v), (z,(true,j),v), weak m g)
  | .inr (.inr (a,i,e)) => wire (lam * weak m g)
      (nodeAlong a i.castSucc) (nodeAlong a i.succ) e
def model (r m q : ℕ) (U d g lam μ : ℝ) : Cell (Orb r m) (Inside r m q) (Channel m q) where
  U := U
  potential := fun _ => -μ
  inner := inside d g lam
  outer := fun a e => wire (lam * weak m g) (wallAlong r a) none e
def corner (r : ℕ) (a : Copy m) (j : Fin 4) : Orb r m := (none,a,j)
end Square
namespace Molecule
abbrev Atom := Fin 4 ⊕ Fin 3
abbrev Orb (r m : ℕ) := Bead r × Copy m × Atom
abbrev FLink := Bool × Bool × Bool
abbrev Channel (m : ℕ) := Copy m × Copy m × FLink
abbrev Inside (r m : ℕ) :=
  (Bead r × Copy m × ((Fin 4 × Bool) ⊕ Bool)) ⊕
  (Bead r × Channel m) ⊕ (Bool × Fin r × Channel m)
def pm (b : Bool) : ℝ := if b then -1 else 1
def endpt (b k : Bool) : Atom := .inl (if k then (if b then 3 else 2) else (if b then 1 else 0))
def B (j : Fin 4) : Bool := decide (j.val % 2 = 1)
def offset (μ α : ℝ) : Atom → ℝ
  | .inl j => pm (B j) * μ
  | .inr k => if k = 2 then 0 else pm (decide (k = 1)) * α
def core (d t : ℝ) (s : Bool) : (Fin 4 × Bool) ⊕ Bool → Link Atom
  | .inl (j,false) => (.inl j,.inr (if B j then 1 else 0),1)
  | .inl (j,true) => (.inl j,.inr 2,t)
  | .inr b => (endpt b false,endpt b true,pm s * pm b * d)
variable {r m : ℕ}
def viaF (w : ℝ) (z z' : Bead r) (a : Channel m) : Link (Orb r m) :=
  let (l,k,b,i,j) := a
  ((z,l,endpt b i),(z',k,endpt b j),w * pm i * pm j / 2)
def M (m : ℕ) : ℝ := 2*((m:ℝ)+1)
def between (r m : ℕ) (g C : ℝ) : ℝ := g * Real.sqrt (((r:ℝ)+1) * C) / M m
def inside (d t g C : ℝ) : Inside r m → Link (Orb r m)
  | .inl (z,a,i) =>
      let (j,k,w) := core d t a.1 i
      ((z,a,j),(z,a,k),w)
  | .inr (.inl (z,e)) =>
      viaF (if order e.1 < order e.2.1 then g / Real.sqrt (M m) else 0) z z e
  | .inr (.inr (a,i,e)) =>
      viaF (between r m g C) (nodeAlong a i.castSucc) (nodeAlong a i.succ) e
/-- The constant 7νg² per molecule is immaterial for every normalized trace. -/
def model (r m : ℕ) (U d μ t α g C ν : ℝ) : Cell (Orb r m) (Inside r m) (Channel m) where
  U := U
  potential := fun p => -U/2 + pm p.2.1.1 * offset μ α p.2.2 - ν*g^2
  inner := inside d t g C
  outer := fun a e => viaF (between r m g C) (wallAlong r a) none e
def corner (r : ℕ) (a : Copy m) (j : Fin 4) : Orb r m := (none,a,.inl j)
end Molecule
section
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    {m n : ℕ} (c : Cell P I E) (v : Copy m → Fin 4 → P)
def avgPair (x : Site n) : Op (Mode n P) := (Fintype.card (Copy m) : ℝ)⁻¹ • ∑ a : Copy m, pair (v a) x
def avgCorr (k : Option ℕ) (β : ℝ) (x y : Site n) : ℝ :=
  thermal k (H c n) β (avgPair v x * (avgPair v y)ᵀ)
end
section
open NormedSpace
open scoped Matrix.Norms.Operator
abbrev CM (I : Type) := Matrix I I ℂ
def liftR {I : Type} (A : Matrix I I ℝ) : CM I := A.map Complex.ofReal
variable {J : Type} {n : ℕ}
abbrev LinkField (n : ℕ) := Bond n → ℂ
def gen (A : Matrix J J ℝ) (T : Bond n → Matrix J J ℝ) (w a : LinkField n) : CM J :=
  liftR A + ∑ e, ((w e * Complex.exp (a e)) • liftR (T e) +
    (w e * Complex.exp (-a e)) • liftR (T e)ᵀ)
variable (A : Matrix J J ℝ) (T : Bond n → Matrix J J ℝ)
variable [Fintype J] [DecidableEq J] (B : Matrix J J ℝ)
def linkTrace (w a : LinkField n) : ℂ := (exp (gen A T w a) * liftR B).trace
def allTrace (a : LinkField n) : ℂ := linkTrace A T 1 1 a
def seam (i : Bool) : LinkField n := fun e => (Complex.I / 2) * (cross i (e,false) : ℂ)
def twistedTrace (i : Bool) (z : ℂ) : ℂ := allTrace A T (z • seam i)
abbrev States (P : Type) (n : ℕ) (k : Option ℕ) := Sector (Mode n P) k
abbrev RealOp (P : Type) (n : ℕ) (k : Option ℕ) := Matrix (States P n k) (States P n k) ℝ
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (k : Option ℕ) (β : ℝ)
def localGen (n : ℕ) : RealOp P n k := (-β) • block k (∑ x : Site n, onsite c x)
def edgeGen (e : Bond n) : RealOp P n k := (-β) • block k (transfer c e)
end
section
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (n : ℕ) (k : Option ℕ) (β : ℝ) (i : Bool)
def phaseZ (z : ℂ) : ℂ := twistedTrace (localGen c k β n) (edgeGen c k β) i z
def free (t : ℝ) : ℝ := (-β⁻¹) * Real.log (phaseZ c n k β i t).re
def stiffness : ℝ := deriv (deriv (free c n k β i)) 0
end
namespace Seven
def rad : ℝ := 1/10^12
structure Region (U d μ t α : ℝ) : Prop where
  rep : |U-2| ≤ rad
  dia : |d-517/1000| ≤ rad
  pot : |μ| ≤ rad
  endpt : |t-1| ≤ rad
  aux : |α| ≤ rad
end Seven
namespace Wake
section
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (n : ℕ) (k : Option ℕ) (β : ℝ)
def price (t u : ℝ) :=
  -β⁻¹ * Real.log (allTrace (localGen c k β n) (edgeGen c k β)
    ((0:LinkField n) + (t:ℂ) • seam false + (u:ℂ) • seam true)).re

def Flat :=
  ∀ (t u : ℝ) (i : Bool),
    |price c n k β t u - price c n k β 0 0| + |stiffness c n k β i| ≤ (3/4:ℝ)^side n
end
end Wake
namespace SpinWave
def single (K : ℝ) (j : ℤ) := Real.exp (-((j:ℝ)^2)/(2*K))
def weighted (K : ℝ) (j : ℤ) := (j:ℝ)^2 * single K j
def variance (K : ℝ) := (∑' j, weighted K j) / (∑' j, single K j)
def curve (K t : ℝ) := (∑' j : ℤ, Real.cos ((j:ℝ)*t) * single K j) / (∑' j, single K j)
def shift (β K t : ℝ) := (-β⁻¹) * Real.log (curve K t)
abbrev Point := ℤ × ℤ
def place (n : ℕ) (x : Point) : Site n := (x.1,x.2)
def radius (x y : Point) := max (x.1-y.1).natAbs (x.2-y.2).natAbs
def eta (K : ℝ) := 1/(2*Real.pi*K)
def ratio (d : ℕ) (s : ℝ) := -Real.log s / Real.log (1+(d:ℝ))
def Power (K : ℝ) (d : ℕ) (s : ℝ) := 1/512*(1+(d:ℝ))^(-eta K) ≤ s ∧ s ≤ 1/3*(1+(d:ℝ))^(-eta K)
variable {X : Type}
abbrev Boxes (X : Type) := ∀ n, X → Site n → Site n → ℝ
abbrev Kernel (X : Type) := X → Point → Point → ℝ
def Bounds (V : Boxes X) (n : ℕ) (K : ℝ) := ∀ x y : Site n, x ≠ y → ∀ a, Power K (R (x-y)) (V n a x y)
def Local (V : Boxes X) (φ : ℕ → ℕ) (G : Kernel X) :=
  ∀ x y : Point, x ≠ y → ∀ a, Tendsto
    (fun i => V (φ i) a (place (φ i) x) (place (φ i) y)) atTop (𝓝 (G a x y))
def Decay (G : Kernel X) (K : ℝ) :=
  (∀ x y : Point, x ≠ y → ∀ a, Power K (radius x y) (G a x y)) ∧
  ∀ (x y : ℕ → Point) (a : ℕ → X), Tendsto (fun i => radius (x i) (y i)) atTop atTop →
    Tendsto (fun i => ratio (radius (x i) (y i)) (G (a i) (x i) (y i))) atTop (𝓝 (eta K))
def Coupled (κ : ℕ → ℝ) (V : Boxes X) (F : ℕ → Bool → ℝ) (β c : ℝ) :=
  (∀ᶠ n in atTop, c ≤ κ n ∧ κ n ≤ 4000*c ∧ Bounds V n (κ n)) ∧
  (∀ b, Tendsto (fun n => β * F n b - variance (κ n)) atTop (𝓝 0)) ∧
  (∀ (x y : ∀ n, Site n) (a : ℕ → X), Tendsto (fun n => R (x n-y n)) atTop atTop →
    Tendsto (fun n => ratio (R (x n-y n)) (V n (a n) (x n) (y n)) - eta (κ n)) atTop (𝓝 0))
def Identified (φ : ℕ → ℕ) (κ : ℕ → ℝ) (F : ℕ → Bool → ℝ) (β c K : ℝ) :=
  c ≤ K ∧ K ≤ 4000*c ∧ 0 < eta K ∧ 0 < variance K / β ∧
  Tendsto (κ ∘ φ) atTop (𝓝 K) ∧
  ∀ b, Tendsto (fun i => F (φ i) b) atTop (𝓝 (variance K / β))
def euclid (x y : Point) := Real.sqrt (((x.1:ℝ)-y.1)^2 + ((x.2:ℝ)-y.2)^2)
def lattice := (⨆ r : ℕ, (∑ k ∈ range r, 2/(2*(k:ℝ)+1)) - Real.log (1+(r:ℝ))) - Real.log 2 / 2
def Network (R₀ : ∀ n, Site n → Site n → ℝ) :=
  ∀ n x y, ∃ f : Site n → ℝ, R₀ n x y = f x - f y ∧ ∀ z,
    (∑ i : Bool, (2*f z - f (z+step i) - f (z-step i))) =
      (if z = x then 1 else 0) - (if z = y then 1 else 0)
def displaced {n : ℕ} (K : ℝ) (x y : Site n) :=
  let z (i : Bool) (u : Site n) := (coord i u).val / (side n:ℝ)
  ∑' w : Bool → ℤ, Real.exp (-(∑ i, ((w i:ℝ) + (z i y-z i x))^2)/(2*K))
def correct {n : ℕ} (K q r : ℝ) (x y : Site n) :=
  Real.exp (-Real.log q * r) * (∑' j, single K j)^2 /
    (displaced K x y * Real.exp (lattice * eta K))
def Wound {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    (G : Cell P I E) (k : ℕ → Option ℕ) (β : ℝ) (q : ℕ → ℝ) :=
  ∀ᶠ n in atTop, ∃ c : (Bool → ℤ) → ℝ, 0 < c 0 ∧
    q n = c (fun i => if i then 0 else 2) / c 0 ∧
    ∀ z : Bool → ℂ, HasSum (fun j : Bool → ℤ => Complex.exp (∑ i, z i * (j i:ℂ)) * (c j:ℂ))
      (allTrace (localGen G (k n) β n) (edgeGen G (k n) β)
        (fun e => ((-2*Complex.I * z e.2) • seam e.2) e))
def Profile {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    (G : Cell P I E) (k : ℕ → Option ℕ) (β : ℝ) (V : Boxes X) (W : Kernel X) (K : ℝ) :=
  ∃ A : ℝ, 0 < A ∧ (1/512*((1:ℝ)/2)^eta K ≤ A ∧ A ≤ 1/3*(2:ℝ)^eta K) ∧
    (∀ x y : ℕ → Point, Tendsto (fun n => radius (x n) (y n)) atTop atTop →
      TendstoUniformly (fun n a => (euclid (x n) (y n))^eta K * W a (x n) (y n))
        (fun _ => A) atTop) ∧
    ∃ q R₀, Wound G k β q ∧ Network R₀ ∧
      Tendsto q atTop (𝓝 (Real.exp (-1/(2*K)))) ∧
      ∀ x y : ∀ n, Site n, Tendsto (fun n => R (x n-y n)) atTop atTop →
        TendstoUniformly (fun n a => correct K (q n) (R₀ n (x n) (y n)) (x n) (y n) *
          V n a (x n) (y n)) (fun _ => A) atTop
end SpinWave
namespace PairScale
def Peak {J : Type} [Fintype J] (A : Matrix J J ℝ) (r : ℝ) :=
  (∃ v, v ⬝ᵥ v = 1 ∧ A *ᵥ v = r • v) ∧
  ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ r * (v ⬝ᵥ v)
def normalize {n : ℕ} {J : Type} [Fintype J] (U : Site n → J → Site n → J → ℝ) :
    Matrix (Site n × J) (Site n × J) ℝ :=
  Matrix.of fun i j => U i.1 i.2 j.1 j.2 / (Fintype.card J:ℝ)
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
  (G : Cell P I E) (v : Copy m → Fin 4 → P) (j : ℕ → Option ℕ) (β : ℝ)
def correlation (n : ℕ) := normalize (fun (x : Site n) i y l => corr G (j n) β (v i) (v l) x y)
def Scaling (κ : ℕ → ℝ) (K : ℝ) :=
  ∃ r : ℕ → ℝ, (∀ n, Peak (correlation G v j β n) (r n)) ∧
    (∀ᶠ n in atTop, (side n:ℝ)^(2-SpinWave.eta (κ n))/1024 ≤ r n ∧
          r n ≤ 8*(side n:ℝ)^(2-SpinWave.eta (κ n))) ∧
    Tendsto r atTop atTop ∧ Tendsto (fun n => r n/(side n:ℝ)^2) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.log (r n) / Real.log (side n)) atTop (𝓝 (2-SpinWave.eta K))
def Limited :=
  ∃ r : ℕ → ℝ, (∀ n, Peak (correlation G v j β n) (r n)) ∧
    ∀ᶠ n in atTop, |r n| ≤ 3072
def Subextensive :=
  ∃ r : ℕ → ℝ, (∀ n, Peak (correlation G v j β n) (r n)) ∧
    Tendsto (fun n => r n/(side n:ℝ)^2) atTop (𝓝 0)
end PairScale
namespace Result
def FinitePlane :=
  ∀ {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    (G : Cell P I E) {m : ℕ} (v : Copy m → Fin 4 → P) (j : ℕ → Option ℕ),
    (∀ᶠ n in atTop, valid (Mode n P) (j n)) →
    ∀ β : ℝ, 0 < β → PairScale.Subextensive G v j β
def action (b : Bool) (j : Fin 4) : Fin 4 := if b then j+1 else 1-j
def parity (b : Bool) : ℝ := if b then -1 else 1
def Singlet :=
  ∀ {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] (v : X → Bool → I),
    (∀ x y s t, v x s = v y t → x = y ∧ s = t) →
    (∀ i j : I, create order i * create order j + create order j * create order i = 0 ∧
      (create order i)ᵀ * create order j + create order j * (create order i)ᵀ =
        if i = j then 1 else 0) ∧
    ∀ (u : Fin 4 → X) (b : Bool),
      let A := D order (v ∘ u)
      Commute (∑ x, hop order (v x b) (v x (!b))) A ∧
      (∀ s t, A s t ≠ 0 → s.card = t.card + 2) ∧
      D order (fun i => v (u (action b i))) = parity b • A

def Character {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    {m : ℕ} (c : Cell P I E) (v : Copy m → Fin 4 → P) :=
  ∀ b, ∃ (p : P ≃ P) (u : Copy m ≃ Copy m),
    (∀ i j, p (v i j) = v (u i) (action b j)) ∧
    ∀ n : ℕ, ∃ T : Op (Mode n P) →ₐ[ℝ] Op (Mode n P), Function.Injective T ∧
      (∀ A, T Aᵀ = (T A)ᵀ) ∧ (∀ x j s, T (create order (x,j,s)) = create order (x,p j,s)) ∧
      T (H c n) = H c n ∧
      (∀ x i, T (pair (v i) x) = parity b • pair (v (u i)) x) ∧
      ∀ x, T (avgPair v x) = parity b • avgPair v x

def DWave :=
  Singlet ∧ (∀ (r m q : ℕ) (U d g lam μ : ℝ),
    Character (Square.model r m q U d g lam μ) (Square.corner r)) ∧
    ∀ (r m : ℕ) (U d μ t α g C ν : ℝ),
      Character (Molecule.model r m U d μ t α g C ν) (Molecule.corner r)

def Equilibrium :=
  ∀ {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    (G : Cell P I E) (n : ℕ) (k : Option ℕ), valid (Mode n P) k →
    ∀ β : ℝ, 0 < β → ∀ i, phaseZ G n k β i 0 = (Z k (H G n) β : ℂ) ∧
      (∀ t : ℝ, (phaseZ G n k β i t).im = 0 ∧ 0 < (phaseZ G n k β i t).re ∧
        DifferentiableAt ℝ (free G n k β i) t) ∧
      HasDerivAt (deriv (free G n k β i)) (stiffness G n k β i) 0
def Powers (c A : ℝ) {n : ℕ} (x y : Site n) (s : ℝ) :=
  A*(1+(R (x-y):ℝ))^(-(1344000/c)) ≤ s ∧ s ≤ 1/3*(1+(R (x-y):ℝ))^(-(1/(64000*c)))
section
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
  (G : Cell P I E) (v : Copy m → Fin 4 → P) (k : ℕ → Option ℕ)
def values (β : ℝ) : SpinWave.Boxes (Option (Copy m × Copy m)) :=
  fun n a x y => a.elim (avgCorr G v (k n) β x y)
    (fun p => corr G (k n) β (v p.1) (v p.2) x y)
def Smooth (F : ℕ → ℝ → ℝ → ℝ) (β K : ℝ) :=
  HasDerivAt (deriv (SpinWave.shift β K)) (SpinWave.variance K / β) 0 ∧
  ∀ (r : ℕ) (d : ℝ × ℝ),
    let A := fun n (p : ℝ × ℝ) t => F n (p.1+t*d.1) (p.2+t*d.2) - F n 0 0
    let a := fun (p : ℝ × ℝ) t => SpinWave.shift β K (p.1+t*d.1) + SpinWave.shift β K (p.2+t*d.2)
    (∀ p, Differentiable ℝ (iteratedDeriv r (a p))) ∧
    (∀ᶠ n in atTop, ∀ p, Differentiable ℝ (iteratedDeriv r (A n p))) ∧
    TendstoUniformly (fun n p => iteratedDeriv r (A n p) 0) (fun p => iteratedDeriv r (a p) 0) atTop
def FluxAt (G : Cell P I E) (k : ℕ → Option ℕ) (β K : ℝ) :=
  (∀ b, TendstoUniformly (fun n t => free G n (k n) β b t - free G n (k n) β b 0)
    (SpinWave.shift β K) atTop) ∧
  TendstoUniformly
    (fun n (p : ℝ × ℝ) => Wake.price G n (k n) β p.1 p.2 - Wake.price G n (k n) β 0 0)
    (fun p : ℝ × ℝ => SpinWave.shift β K p.1 + SpinWave.shift β K p.2) atTop ∧
  Smooth (fun n => Wake.price G n (k n) β) β K ∧
  Function.Periodic (SpinWave.shift β K) (2*Real.pi) ∧ SpinWave.shift β K 0 = 0 ∧
    ∀ t : ℝ, 0 < t → t < 2*Real.pi → 0 < SpinWave.shift β K t

def Macroscopic (β c K : ℝ) :=
  let V := values G v k β
  let F := fun n => stiffness G n (k n) β
  ∃ κ, SpinWave.Coupled κ V F β c ∧ SpinWave.Identified id κ F β c K ∧
    (∀ (x y : ∀ n, Site n) (a : ℕ → Option (Copy m × Copy m)),
      Tendsto (fun n => R (x n-y n)) atTop atTop →
      Tendsto (fun n => SpinWave.ratio (R (x n-y n)) (V n (a n) (x n) (y n)))
        atTop (𝓝 (SpinWave.eta K))) ∧
    (∃ W, SpinWave.Local V id W ∧ SpinWave.Profile G k β V W K) ∧
    (∀ (φ : ℕ → ℕ) W, StrictMono φ → SpinWave.Local V φ W → SpinWave.Decay W K) ∧
    FluxAt G k β K ∧ PairScale.Scaling G v k β κ K
def Aligned (β c : ℝ) := ∃ K, Macroscopic G v k β c K

def OrderedPlane (β g c A : ℝ) :=
  (∀ᶠ n in atTop, valid (Mode n P) (k n) ∧
    (∀ i, c*g^2 ≤ stiffness G n (k n) β i ∧ stiffness G n (k n) β i ≤ 113*(c*g^2)) ∧
    ∀ x y : Site n, x ≠ y →
      (∀ i j, Powers c A x y (corr G (k n) β (v i) (v j) x y)) ∧
      Powers c A x y (avgCorr G v (k n) β x y)) ∧
  ∀ i, c*g^2 ≤ liminf (fun n => stiffness G n (k n) β i) atTop

def NormalPlane (β : ℝ) :=
  (∀ᶠ n in atTop, ∀ x y : Site n,
    (∀ i j, |corr G (k n) β (v i) (v j) x y| ≤ 96*(1/2:ℝ)^R (y-x)) ∧
    |avgCorr G v (k n) β x y| ≤ 96*(1/2:ℝ)^R (y-x)) ∧
  (∀ i, Tendsto (fun n => stiffness G n (k n) β i) atTop (𝓝 0)) ∧
  (∀ᶠ n in atTop, Wake.Flat G n (k n) β) ∧ PairScale.Limited G v k β

def Phases (g c A b : ℝ) :=
  ∀ β : ℝ, 0 < β →
    (1 ≤ β*g^2 → β*g^2 ≤ 2 → OrderedPlane G v k β g c A ∧ Aligned G v k β c) ∧
    (β*g^2 ≤ b → NormalPlane G v k β)
end
def loading (r m : ℕ) (j : ℕ → ℕ) (n : ℕ) := (j n:ℝ)/(((4*(2*(m+1))*(2*r+1) : ℕ):ℝ) * (side n:ℝ)^2)

/-- N = r+1, M = 2(m+1), Q = 2q. The electron count has no parity restriction. -/
def Canonical :=
  ∀ᶠ c : ℕ in atTop, ∀ᶠ a : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    let r := 4*a+3
    let q := (a+1)*c
    0 < c ∧ 2*q+1 < m+1 ∧ ∃ g₀ b : ℝ, 0 < g₀ ∧ 0 < b ∧ b < 1 ∧
    ∀ U d g lam : ℝ, 3/2 ≤ U → U ≤ 3 → -(1/10) ≤ d → d ≤ 13/20 →
    0 < g → g ≤ g₀ → 9/10 ≤ lam → lam ≤ 11/10 →
    ∀ ρ : ℝ, 0.56 ≤ ρ → ρ ≤ 0.94 → ∀ j : ℕ → ℕ, Tendsto (loading r m j) atTop (𝓝 ρ) →
      Phases (Square.model r m q U d g lam 0) (Square.corner r) (fun n => some (j n)) g c (1/300) b
section
variable {P I E : Type}
def endpoints (G : Cell P I E) (n : ℕ) : Site n × (I ⊕ Bool × E) → Link (Site n × P)
  | (x,.inl i) => let l := G.inner i; ((x,l.1),(x,l.2.1),l.2.2)
  | (x,.inr (a,e)) => let l := G.outer a e; ((x,l.1),(x+step a,l.2.1),l.2.2)
def Graph (G : Cell P I E) (n : ℕ) (t : ℝ) :=
  let L := endpoints G n
  ∃ f : Site n × P → Bool,
    (∀ e, (L e).2.2 ≠ 0 → f (L e).1 ≠ f (L e).2.1 ∧ ((L e).2.2 = 1 ∨ (L e).2.2 = t)) ∧
    (∀ e d, (L e).2.2 ≠ 0 → (L d).2.2 ≠ 0 →
      ((L e).1 = (L d).1 ∧ (L e).2.1 = (L d).2.1) ∨
      ((L e).1 = (L d).2.1 ∧ (L e).2.1 = (L d).1) → e = d) ∧
    ∀ x y, Relation.ReflTransGen (fun u v => ∃ e, (L e).2.2 ≠ 0 ∧
      ((L e).1 = u ∧ (L e).2.1 = v ∨ (L e).1 = v ∧ (L e).2.1 = u)) x y
end
def Bipartite :=
  ∀ᶠ c : ℕ in atTop, ∀ᶠ a : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    let r := 4*a+3
    let q := (a+1)*c
    let j := fun n : ℕ => (3*(2*(m+1))*(2*r+1)*side n^2 : ℕ)
    0 < c ∧ 2*q+1 < m+1 ∧ ∃ g₀ b : ℝ, 0 < g₀ ∧ 0 < b ∧ b < 1 ∧
    ∀ U g : ℝ, 3/2 ≤ U → U ≤ 3 → 0 < g → g ≤ g₀ →
      let G := Square.model r m q U 0 g 1 0
      (0 < Square.weak m g ∧ Square.weak m g < 1) ∧
      (∀ n, Graph G n (Square.weak m g) ∧ loading r m j n = 3/4) ∧
      Phases G (Square.corner r) (fun n => some (j n)) g c (1/300) b
def Crossing (U d X Y : ℝ) :=
  3 ≤ X ∧ X ≤ 6 ∧ 2 ≤ Y ∧ Y ≤ 4 ∧
  (X-2*d)*(X*(X+U)-4*d^2)-8*(2*X+U+4*d) = 0 ∧ ((Y+U)*Y-12)*(Y+2*U)-4*Y = 0
def Grand :=
  ∀ᶠ c : ℕ in atTop, ∀ᶠ a : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    let r := 4*a+3
    let q := (a+1)*c
    0 < c ∧ 2*q+1 < m+1 ∧ ∃ g₀ b : ℝ, 0 < g₀ ∧ 0 < b ∧ b < 1 ∧
    ∀ U d : ℝ, 3/2 ≤ U → U ≤ 3 → -(1/10) ≤ d → d ≤ 13/20 →
    ∃ X Y : ℝ, Crossing U d X Y ∧ ∀ g lam δ : ℝ,
      0 < g → g ≤ g₀ → 9/10 ≤ lam → lam ≤ 11/10 → |δ| ≤ 12 →
      Phases (Square.model r m q U d g lam ((X-Y)/2 + δ*g^2)) (Square.corner r)
        (fun _ => none) g c (1/300) b
def Molecular :=
  ∀ᶠ c : ℝ in atTop, ∀ᶠ r : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    0 < c ∧ ∃ g₀ b : ℝ, 0 < g₀ ∧ 0 < b ∧ b < 1 ∧
    ∀ U d μ t α : ℝ, Seven.Region U d μ t α → ∀ ν g : ℝ, |ν| ≤ 11 → 0 < g → g ≤ g₀ →
      Phases (Molecule.model r m U d μ t α g c ν) (Molecule.corner r)
        (fun _ => none) g c (1/520) b
def occupation {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    (G : Cell P I E) (β : ℝ) (n : ℕ) :=
  2 * thermal none (H G n) β (Matrix.diagonal fun a => (a.card : ℝ)) /
    (Fintype.card (Mode n P):ℝ)

def UniformPhase {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
    (G : ℝ → Cell P I E) (v : Copy m → Fin 4 → P) (β : ℝ) (K : ℝ → ℝ) (S : Set ℝ) :=
  ContinuousOn K S ∧
  (∀ b, TendstoUniformlyOn (fun n s => stiffness (G s) n none β b)
    (fun s => SpinWave.variance (K s) / β) atTop S) ∧
  ∀ x y : SpinWave.Point, x ≠ y → ∀ i, ∃ f : ℝ → ℝ, ContinuousOn f S ∧
    TendstoUniformlyOn (fun n s => values (G s) v (fun _ => none) β n i
      (SpinWave.place n x) (SpinWave.place n y)) f atTop S

def ByDensity {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
    (G : ℝ → Cell P I E) (v : Copy m → Fin 4 → P) (β : ℝ) (K ρ : ℝ → ℝ) (S B : Set ℝ)
    (W : ℝ → SpinWave.Kernel (Option (Copy m × Copy m))) :=
  ∃ A q : ℝ → ℝ, ContinuousOn A S ∧ ContinuousOn q B ∧
    ContinuousOn (K ∘ q) B ∧ ContinuousOn (A ∘ q) B ∧ (∀ b ∈ B, q b ∈ S ∧ ρ (q b) = b) ∧
    (∀ s ∈ S, 0 < A s ∧ SpinWave.Local (values (G s) v (fun _ => none) β) id (W s)) ∧
    ∀ x y : ℕ → SpinWave.Point, Tendsto (fun n => SpinWave.radius (x n) (y n)) atTop atTop →
      ∀ i, TendstoUniformlyOn (fun n s =>
        SpinWave.euclid (x n) (y n) ^ SpinWave.eta (K s) * W s i (x n) (y n)) A atTop S
def fieldRange := Set.Icc (-0.400 : ℝ) 0.400
def Reservoir (r m q c : ℕ) (U d X Y J Z h g lam β : ℝ) :=
  let G := fun γ => Square.model r m q U d g lam
    ((X-Y)/2 + ((h+γ*(J+Z))/2)*g^2)
  ∃ (ρ K : ℝ → ℝ) (w : ℝ), 0.49 < w ∧ w < 1/2 ∧
    1/2 - 1/(1+Real.exp (β*g^2*J*w)) = w ∧
    (∀ γ : ℝ, |γ| < 201/500 → Tendsto (occupation (G γ) β) atTop (𝓝 (ρ γ))) ∧
    StrictMonoOn ρ fieldRange ∧ ContinuousOn ρ fieldRange ∧
    (∀ δ : ℝ, 0.56 ≤ δ → δ ≤ 0.94 → ∃! γ, γ ∈ fieldRange ∧ ρ γ = δ) ∧
    UniformPhase G (Square.corner r) β K fieldRange ∧
    ∃ W, ByDensity G (Square.corner r) β K ρ fieldRange (Set.Icc 0.56 0.94) W ∧
    ∀ γ ∈ fieldRange, |ρ γ - (3+2*γ)/4| < 0.0012 ∧
      let K₀ := β * ((c:ℝ)*g^2 * (lam^2 * J * (w^2-γ^2)))
      let J₀ := K γ
      0 < K₀ ∧ 0 < J₀ ∧ |J₀-K₀| ≤ K₀⁻¹ ∧
        Macroscopic (G γ) (Square.corner r) (fun _ => none) β c J₀ ∧
        (0.56 ≤ ρ γ → ρ γ ≤ 0.94 → ∀ j : ℕ → ℕ,
          Tendsto (loading r m j) atTop (𝓝 (ρ γ)) →
          Macroscopic (Square.model r m q U d g lam 0) (Square.corner r)
            (fun n => some (j n)) β c J₀ ∧
          SpinWave.Local (values (Square.model r m q U d g lam 0) (Square.corner r)
            (fun n => some (j n)) β) id (W γ))
def Equivalence :=
  ∀ᶠ c : ℕ in atTop, ∀ᶠ a : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    let r := 4*a+3
    let q := (a+1)*c
    0 < c ∧ 2*q+1 < m+1 ∧ ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ U d : ℝ, 3/2 ≤ U → U ≤ 3 → -(1/10) ≤ d → d ≤ 13/20 →
    ∃ X Y J Z h : ℝ, Crossing U d X Y ∧ 38 < J ∧ J < 364 ∧ 31 < Z ∧
      11/100 < J-Z ∧ |h| ≤ 3 ∧
      ∀ g lam β : ℝ, 0 < g → g ≤ g₀ → 9/10 ≤ lam → lam ≤ 11/10 → 0 < β →
        1 ≤ β*g^2 → β*g^2 ≤ 2 → Reservoir r m q c U d X Y J Z h g lam β
end Result
namespace Result
def loading7 (r m : ℕ) (j : ℕ → ℕ) (n : ℕ) := (j n:ℝ)/(((7*(2*(m+1))*(2*r+1) : ℕ):ℝ) * (side n:ℝ)^2)
def MolecularReservoir (r m : ℕ) (c U d μ t α J v g β : ℝ) :=
  let G := fun γ => Molecule.model r m U d μ t α g c (J*(1+v)*γ/2)
  ∃ (ρ K : ℝ → ℝ) (w : ℝ), 0.49 < w ∧ w < 1/2 ∧
    1/2 - 1/(1+Real.exp (β*g^2*J*w)) = w ∧
    (∀ γ : ℝ, |γ| < 201/500 → Tendsto (occupation (G γ) β) atTop (𝓝 (ρ γ))) ∧
    StrictMonoOn ρ fieldRange ∧ ContinuousOn ρ fieldRange ∧
    (∀ δ : ℝ, 0.90 ≤ δ → δ ≤ 1.10 → ∃! γ, γ ∈ fieldRange ∧ ρ γ = δ) ∧
    UniformPhase G (Molecule.corner r) β K fieldRange ∧
    ∃ W, ByDensity G (Molecule.corner r) β K ρ fieldRange (Set.Icc 0.90 1.10) W ∧
    ∀ γ ∈ fieldRange, |ρ γ - (7+2*γ)/7| < 0.0004 ∧
      let K₀ := β * (c*g^2 * (J * (w^2-γ^2)))
      let J₀ := K γ
      0 < K₀ ∧ 0 < J₀ ∧ |J₀-K₀| ≤ K₀⁻¹ ∧
        Macroscopic (G γ) (Molecule.corner r) (fun _ => none) β c J₀ ∧
        (0.90 ≤ ρ γ → ρ γ ≤ 1.10 → ∀ j : ℕ → ℕ,
          Tendsto (loading7 r m j) atTop (𝓝 (ρ γ)) →
          Macroscopic (Molecule.model r m U d μ t α g c 0) (Molecule.corner r)
            (fun n => some (j n)) β c J₀ ∧
          SpinWave.Local (values (Molecule.model r m U d μ t α g c 0) (Molecule.corner r)
            (fun n => some (j n)) β) id (W γ))
def MolecularEquivalence :=
  ∀ᶠ c : ℝ in atTop, ∀ᶠ r : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    0 < c ∧ ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ U d μ t α : ℝ, Seven.Region U d μ t α →
    ∃ J v : ℝ, 66.5 < J ∧ J < 69.7 ∧ 1.10 < v ∧ v < 1.25 ∧
      ∀ g β : ℝ, 0 < g → g ≤ g₀ → 0 < β → 1 ≤ β*g^2 → β*g^2 ≤ 2 →
        MolecularReservoir r m c U d μ t α J v g β

def MolecularCanonical :=
  ∀ᶠ c : ℝ in atTop, ∀ᶠ r : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    0 < c ∧ ∃ g₀ b : ℝ, 0 < g₀ ∧ 0 < b ∧ b < 1 ∧
    ∀ U d μ t α g : ℝ, Seven.Region U d μ t α → 0 < g → g ≤ g₀ →
    ∀ ρ : ℝ, 0.90 ≤ ρ → ρ ≤ 1.10 → ∀ j : ℕ → ℕ, Tendsto (loading7 r m j) atTop (𝓝 ρ) →
      Phases (Molecule.model r m U d μ t α g c 0) (Molecule.corner r)
        (fun n => some (j n)) g c (1/520) b
end Result

/- The staggered four-site crystal. There are 64 squares in each cell. -/
namespace Local
abbrev Orb := Fin 8
def slot (j : Fin 4) (b : Bool) : Orb :=
  if b then ⟨j.val+4,Nat.add_lt_add_right j.isLt 4⟩ else ⟨j.val,Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right 4 4)⟩
def cubic (d : ℝ) := d^3 - (1+Real.sqrt 2)*d^2 -
  (8+3*Real.sqrt 2)*d + 4+3*Real.sqrt 2
end Local
namespace Mirror
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def corrHop (i j : ι) := hop order i j + hop order j i
def hub (i j : ι) := number i + number j - (2:ℝ) • (number i * number j)
def phase (k x : ℝ) := Complex.exp (↑(k*x) * Complex.I)
def bond (i j : ι) (t k x : ℝ) :=
  t • (phase k x • liftR (hop order i j)) + t • (phase (-k) x • liftR (hop order j i))
def equilibrium (β : ℝ) (z : ℝ → ℂ) (x : ℝ) := -β⁻¹ * Real.log (z x).re
def response (β : ℝ) (z : ℝ → ℂ) := deriv (deriv (equilibrium β z)) 0
structure StrictResponse (β : ℝ) (z : ℝ → ℂ) : Prop where
  real : ∀ x, (z x).im = 0
  pos : ∀ x, 0 < (z x).re
  periodic : ∀ x, z (x + 4*Real.pi) = z x
  lower : ∀ x, Real.cos (x/2) ≠ 1 → equilibrium β z 0 < equilibrium β z x
  finite_diff : ∀ x > 0, 2 * ((z 0).re - (z x).re) ≤ β * (z 0).re * response β z * x^2
  positive : 0 < response β z
end Mirror
namespace Crystal
open Mirror NormedSpace
open scoped Matrix.Norms.Operator
variable {n d : ℕ}
abbrev Cycle (d : ℕ) := ZMod (2*(d+1))
def tone (x : Cycle d) := (-1:ℝ)^x.val
abbrev Grid (n d : ℕ) := Fin n → Cycle d
def step {I : Type} [DecidableEq I] (i : I) (x : I → Cycle d) (j : I) := if j = i then x j + 1 else x j
def symbol (r : ℕ) (x : Grid n d) := ∏ i, if i.val < r then tone (x i) else 1
def paint (x : Grid n d) := symbol n x
def direction (a : Fin n) (x : Grid n d) := symbol a.val x
def volume (n d : ℕ) := (Fintype.card (Grid n d) : ℝ)
section
abbrev Modes (n d : ℕ) (A : Type) := Grid n d × A
structure UnitCell (A P E : Type) where
  onsite : P → A × A
  localEdge : E → A × A
  amplitude : E → ℝ
variable {A P E : Type} [Fintype A] [DecidableEq A] [Fintype P] [Fintype E]
  (u : UnitCell A P E)
def home (x : Grid n d) : Op (Modes n d A) :=
  (∑ p, hub (x,(u.onsite p).1) (x,(u.onsite p).2)) +
    ∑ i, (paint x * u.amplitude i) •
      corrHop (x,(u.localEdge i).1) (x,(u.localEdge i).2)
def near (A : Type) [Fintype A] [DecidableEq A] (g : ℝ) (i : Fin n) (x : Grid n d) :=
  ∑ v : A, (g * direction i x) • corrHop (step i x,v) (x,v)
def plain (u : UnitCell A P E) (g : ℝ) (n d : ℕ) : Op (Modes n d A) :=
  -((∑ x, home u x) + ∑ i, ∑ x, near A g i x)
def thread (a : Fin n) (b : Cycle d) (i : Fin n) (x : Grid n d) : ℝ :=
  if i = a ∧ x a + 1 = b then 1/2 else 0
def drive (A : Type) [Fintype A] [DecidableEq A] (g : ℝ)
    (a : Fin n) (b : Cycle d) (θ : ℝ) (i : Fin n) (x : Grid n d) :=
  ∑ v : A, bond (step i x,v) (x,v) (g * direction i x) (thread a b i x) θ
def H (g : ℝ) (a : Fin n) (b : Cycle d) (θ : ℝ) :=
  -(liftR (∑ x : Grid n d, home u x) + ∑ i, ∑ x, drive A g a b θ i x)
def Z (g β : ℝ) (a : Fin n) (b : Cycle d) (θ : ℝ) := (exp ((-β) • H u g a b θ)).trace
end
abbrev Tile (M : ℕ) := Fin M × Local.Orb
abbrev Position (M : ℕ) := Fin M × Fin 4
abbrev Pair (M : ℕ) := {ij : Fin M × Fin M // ij.1 < ij.2}
abbrev LocalLinks (M : ℕ) :=
  (Fin M × (Fin 4 ⊕ Fin 2) × Bool) ⊕ (Pair M × Local.Orb)
def ends : Fin 4 ⊕ Fin 2 → Fin 4 × Fin 4
  | .inl i => (i,i+1)
  | .inr i => (⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 2)⟩,⟨i.val+2,Nat.add_lt_add_right i.isLt 2⟩)
def squares (M : ℕ) (δ g : ℝ) : UnitCell (Tile M) (Position M) (LocalLinks M) where
  onsite p := ((p.1,Local.slot p.2 false),(p.1,Local.slot p.2 true))
  localEdge
    | .inl (a,j,σ) => ((a,Local.slot (ends j).1 σ),(a,Local.slot (ends j).2 σ))
    | .inr (p,i) => ((p.val.1,i),(p.val.2,i))
  amplitude
    | .inl (_,.inl _,_) => 1
    | .inl (_,.inr _,_) => δ
    | .inr _ => g
variable {M : ℕ}
def pair (x : Grid n d) (a : Fin M) := D order (fun i σ => (x,a,Local.slot i σ))
def totalPair (M : ℕ) (x : Grid n d) := ((M:ℝ)⁻¹) • ∑ a : Fin M, pair x a
def stiffness3 (m : ℕ) (δ g β : ℝ) (a : Fin 3) (b : Cycle (2*m)) :=
  (↑(2*(2*m+1) : ℕ) : ℝ)⁻¹ * Mirror.response β (Z (squares 64 δ g) g β a b)
def stiffness2 (m : ℕ) (δ g β : ℝ) (a : Fin 2) (b : Cycle (2*m)) :=
  Mirror.response β (Z (squares 64 δ g) g β a b)
abbrev Full (n d M : ℕ) := Modes n d (Tile M)
abbrev Electron (n d : ℕ) := Full n d 64
abbrev PairBasis (n d : ℕ) := {p : Electron n d × Electron n d //
  p.1.2.2 < p.2.2.2 ∨ (p.1.2.2 = p.2.2.2 ∧ order p.1 < order p.2)}
def makePair (p : PairBasis n d) := create order p.val.1 * create order p.val.2
namespace Sheet
abbrev Board (d : ℕ) := Grid 2 d
inductive Route (x : Board d) : ℕ → Board d → Prop
  | stay : Route x 0 x
  | next {k y z} : Route x k y → ∀ a, (z = step a y ∨ y = step a z) → Route x (k+1) z
end Sheet
end Crystal
namespace Result
open Crystal
variable {n d : ℕ}
def expect {ι : Type} [Fintype ι] [DecidableEq ι] (H : Op ι) (β : ℝ) (A : Op ι) :=
  let W := NormedSpace.exp ((-β) • H)
  (W * A).trace / W.trace

def Extensive {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
    (H : Op ι) (β : ℝ) (B : J → Op ι) (s : ℝ) :=
  ∃ (e : ℝ) (v : J → ℝ), s ≤ e ∧ v ⬝ᵥ v = 1 ∧
    (Matrix.of fun i j => expect H β (B i * (B j)ᵀ)) *ᵥ v = e • v
def squareH (n d : ℕ) (δ g : ℝ) := plain (squares 64 δ g) g n d
def squareCorr (δ g β : ℝ) (x y : Grid n d) :=
  expect (squareH n d δ g) β (totalPair 64 x * (totalPair 64 y)ᵀ)
def AtRoot (δ : ℝ) := 0.6173374 ≤ δ ∧ δ ≤ 0.6173375 ∧ Local.cubic δ = 0

def Cubic :=
  (∃! δ, AtRoot δ) ∧ ∀ δ, AtRoot δ → ∀ g : ℝ, 0 < g → g ≤ 10^(-18:ℤ) →
    ∀ β : ℝ, 0 < β → 1/200 ≤ β*g^2 →
    (∀ d : ℕ, 128 ≤ d → Even d →
      (∀ x y : Grid 3 d, x ≠ y → 0.00507 ≤ squareCorr δ g β x y) ∧
      Extensive (squareH 3 d δ g) β (makePair (n:=3) (d:=d)) (512*(volume 3 d-1)*0.00507)) ∧
    (∀ m : ℕ, 200000000 ≤ 2*(2*m+1) → β*g^2 ≤ 0.001 * volume 3 (2*m) →
      ∀ a b, 10^(-8:ℤ)*g^2 < stiffness3 m δ g β a b) ∧
    ∀ (a : Fin 3) (b : (m : ℕ) → Crystal.Cycle (2*m)),
      ((10^(-8:ℤ)*g^2 : ℝ) : EReal) ≤
        liminf (fun m => (stiffness3 m δ g β a (b m) : EReal)) atTop

def Planar :=
  ∀ δ, AtRoot δ → ∀ g : ℝ, 0 < g → g ≤ 10^(-18:ℤ) →
    (∀ d : ℕ, 0 < d → Even d → ∀ β : ℝ,
      (∀ (x y : Grid 2 d), x ≠ y → ∀ k : ℕ, (d+1 ≤ k ∨ Sheet.Route x k y) →
        1+Real.log ((k:ℝ)+1) ≤ β*g^2 → 0.01105 ≤ squareCorr δ g β x y) ∧
      (1+Real.log (((d+1:ℕ):ℝ)+1) ≤ β*g^2 →
        Extensive (squareH 2 d δ g) β (makePair (n:=2) (d:=d)) (512*(volume 2 d-1)*0.01105))) ∧
    (∀ x y : (m : ℕ) → Grid 2 (2*m), (∀ᶠ m in atTop, x m ≠ y m) →
      0.011 < liminf (fun m => liminf (fun β => squareCorr δ g β (x m) (y m)) atTop) atTop) ∧
    ∀ (m : ℕ) (β : ℝ), 10000 ≤ 2*(2*m+1) → 0 < β →
      10^6 ≤ β*g^2 → 1+Real.log (2*(m:ℝ)+2) ≤ β*g^2 → β*g^2 ≤ volume 2 (2*m) →
      ∀ a b, 10^(-8:ℤ)*g^2 < stiffness2 m δ g β a b

def FiniteCrystal :=
  (∀ n d : ℕ, 0 < n → n ≤ 3 → 0 < d → ∀ g β : ℝ, ∀ δ, AtRoot δ →
    expect (squareH n d δ g) β (∑ i : Electron n d, number i) = 4*64*volume n d) ∧
  ∀ n d : ℕ, Even d → ∀ δ g β : ℝ, 0 < g → 0 < β → ∀ a : Fin n, ∀ b : Crystal.Cycle d,
    Mirror.StrictResponse β (Crystal.Z (squares 64 δ g) g β a b)
end Result

/- Two seven-site molecules in each cell. Local labels are A0,A1,B0,B1,a,b,c. -/
namespace Dimer
open Crystal
variable {n d : ℕ}
abbrev Orb := Fin 14
scoped instance (priority := high) orbEnum : Fintype Orb := Fintype.ofFinite Orb
abbrev Index (n d : ℕ) := Grid n d × Bool
abbrev Link (n d : ℕ) := Grid n d ⊕ (Fin n × Grid n d × Bool × Bool)
def src : Link n d → Index n d
  | .inl x => (x,false)
  | .inr (_,x,a,_) => (x,a)
def dst : Link n d → Index n d
  | .inl x => (x,true)
  | .inr (a,x,_,j) => (Crystal.step a x,j)
def coefficient (r : ℝ) : Link n d → ℝ
  | .inl x => r * paint x
  | .inr (a,x,_,_) => direction a x
abbrev Sites (n d : ℕ) := Index n d × Orb
def slot (j : Fin 7) (b : Bool) : Orb :=
  if b then ⟨j.val+7,Nat.add_lt_add_right j.isLt 7⟩ else ⟨j.val,Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right 7 7)⟩
def countAt (u : Index n d) (i : Fin 7) := number (u,slot i false) + number (u,slot i true)
def onsite (u : Index n d) :=
  ∑ i : Fin 7, ((2:ℝ) • (number (u,slot i false) * number (u,slot i true)) - countAt u i)
def line (u : Index n d) (i j : Fin 7) : Op (Sites n d) :=
  -both (∑ b, hop order (u,slot j b) (u,slot i b))
def core (U D μ t α : ℝ) (u : Index n d) :=
  let T := line u
  let N := countAt u
  let arms := (T 0 4 + T 1 4) + (T 2 5 + T 3 5)
  let hub := (T 0 6 + T 1 6) + (T 2 6 + T 3 6)
  (U/2) • onsite u + paint u.1 • (arms + t • hub +
    (if u.2 then (-1:ℝ) else 1) • (D • (T 0 1-T 2 3) +
      μ • ((N 0+N 1)-(N 2+N 3)) + α • (N 4-N 5)))
abbrev Port := (Bool × Bool) ⊕ Orb
def tip (a j : Bool) : Fin 7 := if a then (if j then 3 else 2) else (if j then 1 else 0)
def op (u : Index n d) (q : Bool) (a : Orb) : Op (Sites n d) :=
  if q then (create order (u,a))ᵀ else create order (u,a)
def port (u : Index n d) (k : Port) (q : Bool) :=
  match k with
  | .inl j => op u q (slot (tip j.1 false) j.2) - op u q (slot (tip j.1 true) j.2)
  | .inr a => op u q a
def weight (ξ : ℝ) (k : Port) := match k with
  | .inl _ => (1-ξ)/2
  | .inr _ => ξ
def crossing (i j : Index n d) (k : Port) :=
  port i k true * port j k false - port i k false * port j k true
def tunnel (i j : Index n d) (ξ : ℝ) := ∑ k, weight ξ k • crossing i j k
def attenuation (ζ : ℝ) (e : Link n d) := match e with
  | .inl _ => 1
  | .inr (_,_,i,j) => if i = j then 1 else 1-ζ
def hop (r ξ ζ : ℝ) (e : Link n d) := coefficient r e • (attenuation ζ e • tunnel (src e) (dst e) ξ)
def h (n d : ℕ) (U D μ t α r ξ ζ g : ℝ) :=
  (∑ u : Index n d, core U D μ t α u) + g • ∑ e : Link n d, hop r ξ ζ e
def dPlus (x : Grid n d) (i : Bool) := D order (fun j b => ((x,i),slot (![0,2,1,3] j) b))
def observable (σ : Option Bool) (x : Grid n d) :=
  match σ with
  | some i => dPlus x i
  | none => (1/2:ℝ) • (dPlus x false + dPlus x true)
def correlation (H : Op (Sites n d)) (β : ℝ) (σ : Option Bool) (x y : Grid n d) :=
  Result.expect H β (observable σ x * (observable σ y)ᵀ)
abbrev Basis (n d : ℕ) := {p : Sites n d × Sites n d //
  p.1.2 < p.2.2 ∨ (p.1.2 = p.2.2 ∧ order p.1 < order p.2)}
def createTwo (p : Basis n d) := create order p.val.1 * create order p.val.2
open NormedSpace
open scoped Matrix.Norms.Operator
def forward (a : Fin n) (x : Grid n d) (g ξ ζ : ℝ) :=
  (g*direction a x) • ∑ i, ∑ j, (if i = j then 1 else 1-ζ) • ∑ k,
    weight ξ k • (Dimer.port (Crystal.step a x,i) k false * Dimer.port (x,j) k true)
def arrival (a : Fin n) (b : Crystal.Cycle d) (g ξ ζ : ℝ) :=
  ∑ x : Grid n d, if x a+1 = b then forward a x g ξ ζ else 0
def insertion {κ : Type} (A : Matrix κ κ ℝ) (θ : ℝ) : CM κ :=
  (Mirror.phase (1/2) θ-1) • liftR A + (Mirror.phase (-(1/2)) θ-1) • liftR Aᵀ
def twisted (H : Op (Sites n d)) (a : Fin n) (b : Crystal.Cycle d) (g ξ ζ θ : ℝ) :=
  liftR H - insertion (arrival a b g ξ ζ) θ
def twistZ (H : Op (Sites n d)) (a : Fin n) (b : Crystal.Cycle d) (g ξ ζ β θ : ℝ) :=
  (exp ((-β) • twisted H a b g ξ ζ θ)).trace
def stiffness (H : Op (Sites n d)) (g ξ ζ β : ℝ) (a : Fin n) (b : Crystal.Cycle d) :=
  Mirror.response β (twistZ H a b g ξ ζ β) / (2*((d:ℝ)+1))^(n-2)
def floorTemp (n d : ℕ) : ℝ := if n = 2 then 10^4*(1+Real.log (((d+1:ℕ):ℝ)+1)) else 100
end Dimer
namespace Dimer
open Crystal Filter Topology
structure Range (n : ℕ) (U D μ t α r ξ ζ : ℝ) : Prop where
  dimensions : 2 ≤ n ∧ n ≤ 3
  single : Seven.Region U D μ t α
  scale : 0 < r
  ratio : 0.62*(2*n:ℝ) ≤ r^2 ∧ r^2 ≤ 0.625*(2*n:ℝ)
  complement : 0 < ξ ∧ ξ ≤ 10^(-60:ℤ)
  off : 0 < ζ ∧ ζ ≤ 10^(-60:ℤ)
abbrev Space (n : ℕ) := Fin n → ℤ
variable {n : ℕ}
def embed (d : ℕ) (x : Space n) : Grid n d := fun i => (x i : Crystal.Cycle d)
def Cluster (V : ℕ → Space n → Space n → ℝ) (φ : ℕ → ℕ) (G : Space n → Space n → ℝ) :=
  ∀ x y, Tendsto (fun i => V (φ i) x y) atTop (𝓝 (G x y))
def Long (V : ℕ → Space n → Space n → ℝ) :=
  (∃ φ G, StrictMono φ ∧ Cluster V φ G) ∧
    ∀ φ G, StrictMono φ → Cluster V φ G →
      ∃ q : ℝ, 0.000105 ≤ q ∧ q ≤ 1 ∧ ∀ a, Tendsto (G a) cofinite (𝓝 q)
def scale : ℝ := (0.0001 / (2+2*(4*((10^140:ℕ):ℝ))^6))^2 / (16*10^14)
end Dimer
namespace Result
open Crystal Dimer
open scoped Dimer

def Condensation :=
  ∀ n U D μ t α r ξ ζ, Dimer.Range n U D μ t α r ξ ζ →
    ∀ g : ℝ, 0 < g → g ≤ 1/10^1000 →
    ∀ d : ℕ, Even d → 10^24 ≤ d → ∀ β : ℝ, 0 < β → floorTemp n d ≤ β*g^2 →
      let H := Dimer.h n d U D μ t α r ξ ζ g
      (∀ σ : Option Bool, 0.000105 * volume n d ^ 2 ≤
        expect H β ((∑ x, Dimer.observable σ x) * (∑ y, Dimer.observable σ y)ᵀ)) ∧
      Extensive H β (Dimer.createTwo (n:=n) (d:=d)) (0.00168 * volume n d)

def LongRange :=
  ∀ n U D μ t α r ξ ζ, Dimer.Range n U D μ t α r ξ ζ →
    ∀ g : ℝ, 0 < g → g ≤ 1/10^1000 →
    ∀ d : ℕ → ℕ, Tendsto d atTop atTop → (∀ᶠ i in atTop, Even (d i)) →
    ∀ β : ℕ → ℝ, (Tendsto β atTop atTop ∨
      ∀ᶠ i in atTop, 0 < β i ∧ floorTemp n (d i) ≤ β i*g^2) →
    ∀ σ : Option Bool, Dimer.Long (n:=n) (fun i x y =>
      correlation (Dimer.h n (d i) U D μ t α r ξ ζ g) (β i) σ (embed (d i) x) (embed (d i) y))

def Rigidity :=
  0 < Dimer.scale ∧ ∀ n U D μ t α r ξ ζ, Dimer.Range n U D μ t α r ξ ζ →
    ∀ g : ℝ, 0 < g → g ≤ 1/10^1000 →
    ∀ d : ℕ, Even d → 10^24 ≤ d → ∀ β : ℝ, floorTemp n d ≤ β*g^2 →
    10^28 ≤ β*g^2 → β*g^2 ≤ volume n d / 10^20 → ∀ a : Fin n, ∀ b : Crystal.Cycle d,
      let H := Dimer.h n d U D μ t α r ξ ζ g
      (∀ θ, (twistZ H a b g ξ ζ β θ).im = 0 ∧ 0 < (twistZ H a b g ξ ζ β θ).re) ∧
      Dimer.scale*g^2 ≤ Dimer.stiffness H g ξ ζ β a b
end Result
namespace Result
open scoped Dimer

def CrystalWave :=
  (∀ n d N : ℕ, ∀ b, ∃ T : Op (Crystal.Full n d N) →ₐ[ℝ] Op (Crystal.Full n d N),
    Function.Injective T ∧ (∀ A, T Aᵀ = (T A)ᵀ) ∧
    (∀ x a j s, T (create order (x,a,Local.slot j s)) =
      create order (x,a,Local.slot (action b j) s)) ∧
    (∀ δ g, T (Crystal.plain (Crystal.squares N δ g) g n d) =
      Crystal.plain (Crystal.squares N δ g) g n d) ∧
    (∀ x a, T (Crystal.pair x a) = parity b • Crystal.pair x a) ∧
    ∀ x, T (Crystal.totalPair N x) = parity b • Crystal.totalPair N x) ∧
  ∀ n d : ℕ, ∀ b, ∃ T : Op (Dimer.Sites n d) →ₐ[ℝ] Op (Dimer.Sites n d),
    Function.Injective T ∧ (∀ A, T Aᵀ = (T A)ᵀ) ∧
    (∀ x i (j : Fin 4) s, T (create order ((x,i),Dimer.slot (![0,2,1,3] j) s)) =
      create order ((x,!i),Dimer.slot (![0,2,1,3] (action b j)) s)) ∧
    (∀ x i j s, T (create order ((x,i),Dimer.slot (![4,5,6] j) s)) =
      create order ((x,!i),Dimer.slot (![5,4,6] j) s)) ∧
    (∀ U D μ t α r ξ ζ g, T (Dimer.h n d U D μ t α r ξ ζ g) =
      Dimer.h n d U D μ t α r ξ ζ g) ∧
    (∀ x i, T (Dimer.dPlus x i) = parity b • Dimer.dPlus x (!i)) ∧
    ∀ x, T (Dimer.observable none x) = parity b • Dimer.observable none x
end Result
namespace Result
open Plaquette.Spec.Crystal
open scoped Plaquette.Spec.Dimer
variable {I X J : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype J]
def ladder (v : X → Bool → I) (b : Bool) := ∑ x, hop order (v x b) (v x (!b))

def GroundAt (H : Op I) (v : X → Bool → I) (x : Fock I → ℝ) :=
  (∃ e : ℝ, x ⬝ᵥ x = 1 ∧ H *ᵥ x = e • x ∧ (∀ y, e * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y) ∧
    (∀ y, H *ᵥ y = e • y → ∃ z : ℝ, y = z • x) ∧
    ∀ B, Tendsto (fun β => expect H β B) atTop (𝓝 (x ⬝ᵥ B *ᵥ x))) ∧
  (∀ u, x u ≠ 0 → 2*u.card = Fintype.card I) ∧ ∀ b, ladder v b *ᵥ x = 0

def Selected (H : Op I) (v : X → Bool → I) (f : Bool → X → X) (D : Op I)
    (F : J → Op I) (c : ℝ) (m : Op I → ℝ) :=
  ∃ (e : ℝ) (z : J → ℝ), c ≤ e ∧ z ⬝ᵥ z = 1 ∧
    (Matrix.of fun i j => m (F i * (F j)ᵀ)) *ᵥ z = e • z ∧
    let B := ∑ i, z i • F i
    0 < m (D * Bᵀ) ∧ (∀ b, Commute (ladder v b) B) ∧
    ∀ b, ∃ T : Op I →ₐ[ℝ] Op I, Function.Injective T ∧ (∀ A, T Aᵀ = (T A)ᵀ) ∧
      (∀ a s, T (create order (v a s)) = create order (v (f b a) s)) ∧ T H = H ∧
      T D = parity b • D ∧ T B = parity b • B

def Condensate (H : Op I) (v : X → Bool → I) (f : Bool → X → X) (D : Op I)
    (F : J → Op I) (c : ℝ) (cold : ℝ → Prop) :=
  (∀ β : ℝ, cold β → Selected H v f D F c (expect H β)) ∧
  ∃ x, GroundAt H v x ∧ Selected H v f D F c (fun B => x ⬝ᵥ B *ᵥ x)
def four (n d M : ℕ) (x : Grid n d × Position M) (s : Bool) : Full n d M :=
  (x.1,x.2.1,Local.slot x.2.2 s)
def seven (n d : ℕ) (x : Dimer.Index n d × Fin 7) (s : Bool) : Dimer.Sites n d :=
  (x.1,Dimer.slot x.2 s)
def exchange (b : Bool) : Equiv.Perm (Fin 7) :=
  (((Equiv.swap 0 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 4 5)).trans
    (if b then Equiv.swap 0 1 else Equiv.refl _)

def GroundState :=
  (∀ n d M : ℕ, 0 < n → Even d → ∀ δ g : ℝ, 0 < g →
    ∃ x, GroundAt (plain (squares M δ g) g n d) (four n d M) x) ∧
  ∀ n U D μ t α r ξ ζ, Dimer.Range n U D μ t α r ξ ζ →
    ∀ d : ℕ, 0 < d → Even d → ∀ g : ℝ, 0 < g →
      ∃ x, GroundAt (Dimer.h n d U D μ t α r ξ ζ g) (seven n d) x

def SquareModes (n d : ℕ) (δ g c r : ℝ) :=
  Condensate (squareH n d δ g) (four n d 64)
    (fun b x => (x.1,x.2.1,action b x.2.2)) (∑ x : Grid n d, totalPair 64 x)
    makePair (512*(volume n d-1)*c) (fun β => 0 < β ∧ r ≤ β*g^2)

def DWaveModes :=
  (∀ δ, AtRoot δ → ∀ g : ℝ, 0 < g → g ≤ 10^(-18:ℤ) → ∀ d : ℕ, Even d →
    (128 ≤ d → SquareModes 3 d δ g 0.00507 (1/200)) ∧
    (0 < d → SquareModes 2 d δ g 0.01105 (1+Real.log (((d+1:ℕ):ℝ)+1)))) ∧
  ∀ n U D μ t α r ξ ζ, Dimer.Range n U D μ t α r ξ ζ →
    ∀ g : ℝ, 0 < g → g ≤ 1/10^1000 → ∀ d : ℕ, Even d → 10^24 ≤ d →
      Condensate (Dimer.h n d U D μ t α r ξ ζ g) (seven n d)
        (fun b x => ((x.1.1,!x.1.2),exchange b x.2))
        (∑ x : Grid n d, Dimer.observable none x) Dimer.createTwo (0.00168*volume n d)
        (fun β => 0 < β ∧ Dimer.floorTemp n d ≤ β*g^2)
open scoped Matrix.Norms.Operator
def price (A : CM I) (β : ℝ) := -β⁻¹ * Real.log (NormedSpace.exp ((-β) • A)).trace.re
def Curved (H : ℝ → CM I) :=
  ∃ E : ℝ → ℝ, (∀ t, IsLeast (spectrum ℝ (H t)) (E t) ∧ Tendsto (price (H t)) atTop (𝓝 (E t))) ∧
    AnalyticAt ℝ E 0 ∧ HasDerivAt E 0 0 ∧ HasDerivAt (deriv E) (deriv (deriv E) 0) 0 ∧
    0 < deriv (deriv E) 0 ∧
    Tendsto (fun β => deriv (deriv (fun t => price (H t) β)) 0) atTop (𝓝 (deriv (deriv E) 0)) ∧
    ∃ C : ℝ, ∀ β : ℝ, 0 < β →
      |deriv (deriv (fun t => price (H t) β)) 0 - deriv (deriv E) 0| ≤ C / β

def GroundCurvature :=
  (∀ n d M : ℕ, 0 < M → Even d → ∀ δ g : ℝ, 0 < g → ∀ a : Fin n, ∀ b : Crystal.Cycle d,
    Curved (Crystal.H (squares M δ g) g a b)) ∧
  ∀ n U D μ t α r ξ ζ, Dimer.Range n U D μ t α r ξ ζ →
    ∀ d : ℕ, 0 < d → Even d → ∀ g : ℝ, 0 < g → ∀ a : Fin n, ∀ b : Crystal.Cycle d,
      Curved (Dimer.twisted (Dimer.h n d U D μ t α r ξ ζ g) a b g ξ ζ)

def lengthFactor (n d : ℕ) := (2*((d:ℝ)+1))^(n-2)
def minimumEnergy (H : ℝ → CM I) (t : ℝ) := sInf (spectrum ℝ (H t))
def thermalCurvature (H : ℝ → CM I) (β : ℝ) := deriv (deriv (fun t => price (H t) β)) 0
def groundCurvature (H : ℝ → CM I) := deriv (deriv (minimumEnergy H)) 0

def inBand (g y : ℝ) := 1/10^44*g^2 ≤ y ∧ y ≤ 10^9*g^2
def limitBand (g : ℝ) (f : ℕ → ℝ) := 1/10^44*g^2 ≤ liminf f atTop ∧
  liminf f atTop ≤ limsup f atTop ∧ limsup f atTop ≤ 10^9*g^2
def UniformRigidity (n : ℕ) (g : ℝ) (r : ℕ → ℝ) {A : ℕ → Type}
    [∀ d, Fintype (A d)] [∀ d, DecidableEq (A d)]
    (H : ∀ d, Fin n → Crystal.Cycle d → ℝ → CM (A d)) :=
  (∀ d : ℕ, 10^25 ≤ d → Even d → ∀ a b, let h := H d a b
    (∀ t, IsLeast (spectrum ℝ (h t)) (minimumEnergy h t)) ∧ AnalyticAt ℝ (minimumEnergy h) 0 ∧
    (∀ β : ℝ, 0 < β → r d ≤ β*g^2 → inBand g (thermalCurvature h β / lengthFactor n d)) ∧
    Tendsto (thermalCurvature h) atTop (𝓝 (groundCurvature h)) ∧
    inBand g (groundCurvature h / lengthFactor n d)) ∧
  ∀ d : ℕ → ℕ, Tendsto d atTop atTop → (∀ᶠ i in atTop, Even (d i)) →
    ∀ (a : ℕ → Fin n) (b : ∀ i, Crystal.Cycle (d i)), let h := fun i => H (d i) (a i) (b i)
    limitBand g (fun i => groundCurvature (h i) / lengthFactor n (d i)) ∧
    ∀ β : ℕ → ℝ, (∀ᶠ i in atTop, 0 < β i ∧ r (d i) ≤ β i*g^2) →
      limitBand g (fun i => thermalCurvature (h i) (β i) / lengthFactor n (d i))

def SquareRigidity :=
  ∀ δ, AtRoot δ → ∀ g : ℝ, 0 < g → g ≤ 10^(-18:ℤ) →
    UniformRigidity 2 g (fun d => 1+Real.log (((d+1:ℕ):ℝ)+1)) (A:=fun d => Fock (Electron 2 d))
      (fun _ a b => Crystal.H (squares 64 δ g) g a b) ∧
    UniformRigidity 3 g (fun _ => 1/200) (A:=fun d => Fock (Electron 3 d))
      (fun _ a b => Crystal.H (squares 64 δ g) g a b)

def MolecularRigidity :=
  ∀ n U D μ t α r ξ ζ, Dimer.Range n U D μ t α r ξ ζ →
    ∀ g : ℝ, 0 < g → g ≤ 1/10^1000 →
    UniformRigidity n g (Dimer.floorTemp n) (A:=fun d => Fock (Dimer.Sites n d))
      (fun d a b => Dimer.twisted (Dimer.h n d U D μ t α r ξ ζ g) a b g ξ ζ)
end Result

end Plaquette.Spec

namespace Plaquette.Result

theorem d_wave : Spec.Result.DWave := by sorry
theorem equilibrium : Spec.Result.Equilibrium := by sorry
theorem canonical_bkt : Spec.Result.Canonical := by sorry
theorem grand_bkt : Spec.Result.Grand := by sorry
theorem molecular_bkt : Spec.Result.Molecular := by sorry
theorem cubic_order : Spec.Result.Cubic := by sorry
theorem planar_order : Spec.Result.Planar := by sorry
theorem finite_crystal : Spec.Result.FiniteCrystal := by sorry
theorem condensation : Spec.Result.Condensation := by sorry
theorem long_range : Spec.Result.LongRange := by sorry
theorem rigidity : Spec.Result.Rigidity := by sorry
theorem chemical_equivalence : Spec.Result.Equivalence := by sorry
theorem crystal_wave : Spec.Result.CrystalWave := by sorry
theorem molecular_canonical : Spec.Result.MolecularCanonical := by sorry
theorem molecular_equivalence : Spec.Result.MolecularEquivalence := by sorry
theorem finite_plane : Spec.Result.FinitePlane := by sorry
theorem ground_state : Spec.Result.GroundState := by sorry
theorem d_wave_modes : Spec.Result.DWaveModes := by sorry
theorem bipartite_bkt : Spec.Result.Bipartite := by sorry
theorem ground_curvature : Spec.Result.GroundCurvature := by sorry
theorem square_rigidity : Spec.Result.SquareRigidity := by sorry
theorem molecular_rigidity : Spec.Result.MolecularRigidity := by sorry

end Plaquette.Result

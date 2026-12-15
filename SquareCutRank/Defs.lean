import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square cut ranks
All prices use natural logarithms. The real optimization uses Admissible.
The array model also satisfies the crossing inequalities in Cone.
-/

namespace SquareCutRank

open Real Set

/-! ## Six log ranks and their prices -/

/-- The four one-site cuts in cyclic order, followed by AB|CD and BC|DA. -/
abbrev CutProfile := Fin 6 → ℝ

def Face (a b r : ℝ) : Prop := |a - b| ≤ r ∧ r ≤ a + b

def Sites (L : ℝ) (x : CutProfile) : Prop :=
  x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 L ∧ x 2 ∈ Icc 0 L ∧ x 3 ∈ Icc 0 L

def Admissible (L : ℝ) (x : CutProfile) : Prop :=
  Sites L x ∧ Face (x 0) (x 1) (x 4) ∧ Face (x 2) (x 3) (x 4) ∧
    Face (x 1) (x 2) (x 5) ∧ Face (x 3) (x 0) (x 5)

noncomputable def t := √(2 : ℝ) - 1

noncomputable def s := (1 - t)/2

noncomputable def squareWeights : CutProfile := ![s,s,s,s,t,t]

noncomputable def dot (w x : CutProfile) : ℝ :=
  w 0 * x 0 + w 1 * x 1 + w 2 * x 2 + w 3 * x 3 + w 4 * x 4 + w 5 * x 5

noncomputable def cutPrice (wts : CutProfile) (x : CutProfile) := dot wts x

noncomputable def stack {m : ℕ} (X : Fin m → CutProfile) : CutProfile := fun i => log (∑ j, exp (X j i))

noncomputable def highest (wts : CutProfile) {m : ℕ} [NeZero m] (X : Fin m → CutProfile) :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => cutPrice wts (X j))

noncomputable def directSumGap (wts : CutProfile) {m : ℕ} [NeZero m] (X : Fin m → CutProfile) :=
  cutPrice wts (stack X) - highest wts X

noncomputable def siteSum (x : CutProfile) : ℝ := x 0 + x 1 + x 2 + x 3

noncomputable def squarePrice (x : CutProfile) : ℝ :=
  s * siteSum x + t * (x 4 + x 5)

noncomputable def spectralRate (x : CutProfile) := exp (squarePrice x/2)

noncomputable def spectralDefect {m : ℕ} (v : Fin m → CutProfile) : ℝ :=
  squarePrice (stack v)-2*log (∑ j, spectralRate (v j))

/-- Grouping equal weights gives the square price used in the spectral bounds. -/
theorem squarePrice_eq (x : CutProfile) : squarePrice x = cutPrice squareWeights x := by
  simp [squarePrice, siteSum, cutPrice, dot, squareWeights]
  ring

/-! ## Competing families for the maximum -/

/-- Contribution from a split of the m summands into groups of sizes k and m-k. -/
noncomputable def J_m (d : ℝ) (m k : ℕ) :=
  log (1 + ((k : ℝ) * ((m : ℝ)-k)/((m : ℝ)^2)) * ((d-1)^2/d))

noncomputable def sideOptimum (d : ℝ) (m : ℕ) :=
  if m % 4 = 2 then s * J_m d m (m/2-1) + (1-s) * J_m d m (m/2)
  else J_m d m (m/2)

noncomputable def bestSquareExcess (d : ℝ) (m : ℕ) :=
  max (sideOptimum d m) (t*J_m (d^2) m (m/2))

noncomputable def verticalProfile (L : ℝ) : CutProfile := ![L, L, L, L, 2*L, 0]

noncomputable def horizontalProfile (L : ℝ) : CutProfile := ![L, L, L, L, 0, 2*L]

noncomputable def ab (L : ℝ) : CutProfile := ![L,L,0,0,0,L]

noncomputable def bc (L : ℝ) : CutProfile := ![0,L,L,0,L,0]

noncomputable def cd (L : ℝ) : CutProfile := ![0,0,L,L,0,L]

noncomputable def da (L : ℝ) : CutProfile := ![L,0,0,L,L,0]

noncomputable def side (L : ℝ) (i : Fin 4) : CutProfile :=
  ![ab L, bc L, cd L, da L] i

/-- Repeating each matching twice lets the two families use the same counting lemma. -/
noncomputable def pair (L : ℝ) (i : Fin 4) : CutProfile :=
  ![verticalProfile L, verticalProfile L, horizontalProfile L, horizontalProfile L] i

def Only {m : ℕ} (Y : Fin 4 → CutProfile) (X : Fin m → CutProfile) :=
  ∀ j, ∃ i, X j = Y i

def FullWire (L : ℝ) (x : CutProfile) : Prop :=
  x = horizontalProfile L ∨ x = verticalProfile L ∨ x = ab L ∨ x = bc L ∨ x = cd L ∨ x = da L

/-! ## Coefficient arrays and the six flattenings -/

def cubeMatrix {K A B C : Type} (X : A → B → C → K) : Matrix A (B × C) K :=
  Matrix.of fun a bc => X a bc.1 bc.2

def turnArray {K A B C D : Type} (X : A → B → C → D → K) : B → C → D → A → K :=
  fun b c d a => X a b c d

def oneCut {K A B C D : Type} (X : A → B → C → D → K) : Matrix A (B × C × D) K :=
  cubeMatrix fun a b cd => X a b cd.1 cd.2

def twoCut {K A B C D : Type} (X : A → B → C → D → K) : Matrix (A × B) (C × D) K :=
  Matrix.of fun ab cd => X ab.1 ab.2 cd.1 cd.2

noncomputable def rawRanks {K A B C D : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] (X : A → B → C → D → K) : Fin 6 → ℕ :=
  ![(oneCut X).rank, (oneCut (turnArray X)).rank, (oneCut (turnArray (turnArray X))).rank,
    (oneCut (turnArray (turnArray (turnArray X)))).rank, (twoCut X).rank, (twoCut (turnArray X)).rank]

noncomputable def rawProfile {K A B C D : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] (X : A → B → C → D → K) : CutProfile := fun i => log (rawRanks X i)

def ValidInput {K A B C D : Type} [Field K] [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] (d : ℕ) (X : A → B → C → D → K) : Prop :=
  (∃ a b c e, X a b c e ≠ 0) ∧ Fintype.card A ≤ d ∧ Fintype.card B ≤ d ∧
    Fintype.card C ≤ d ∧ Fintype.card D ≤ d

/-- The index types and their finite enumerations may vary between summands. -/
abbrev Array4 (K : Type) :=
  Σ A : Type, Σ B : Type, Σ C : Type, Σ D : Type,
    Fintype A × Fintype B × Fintype C × Fintype D × (A → B → C → D → K)

def pack {K A B C D : Type} [a : Fintype A] [b : Fintype B] [c : Fintype C] [d : Fintype D]
    (X : A → B → C → D → K) : Array4 K := ⟨A,B,C,D,a,b,c,d,X⟩

/-- All entries with a mixture of left and right tags are zero. -/
def blockSum {K A B C D E F G H : Type} [Zero K]
    (X : A → B → C → D → K) (Y : E → F → G → H → K) :
    (A ⊕ E) → (B ⊕ F) → (C ⊕ G) → (D ⊕ H) → K
  | .inl a, .inl b, .inl c, .inl d => X a b c d
  | .inr e, .inr f, .inr g, .inr h => Y e f g h
  | _, _, _, _ => 0

def combine {K : Type} [Field K] : Array4 K → Array4 K → Array4 K
  | ⟨A,B,C,D,a,b,c,d,X⟩, ⟨E,F,G,H,e,f,g,h,Y⟩ =>
    let _ : Fintype A := a
    let _ : Fintype B := b
    let _ : Fintype C := c
    let _ : Fintype D := d
    let _ : Fintype E := e
    let _ : Fintype F := f
    let _ : Fintype G := g
    let _ : Fintype H := h
    pack (blockSum X Y)

def directSum {K : Type} [Field K] {m : ℕ} [NeZero m] (X : Fin m → Array4 K) : Array4 K :=
  (List.ofFn X).tail.foldr combine (X 0)

def ValidArray {K : Type} [Field K] (n : ℕ) : Array4 K → Prop
  | ⟨A,B,C,D,a,b,c,d,X⟩ => @ValidInput K A B C D _ a b c d n X

noncomputable def flatteningRanks {K : Type} [Field K] : Array4 K → Fin 6 → ℕ
  | ⟨A,B,C,D,a,b,c,d,X⟩ => @rawRanks K A B C D _ a b c d X

noncomputable def logProfile {K : Type} [Field K] (X : Array4 K) : CutProfile := fun i => log (flatteningRanks X i)

noncomputable def arrayCharge {K : Type} [Field K] (X : Array4 K) := cutPrice squareWeights (logProfile X)

noncomputable def arrayGap {K : Type} [Field K] {m : ℕ} [NeZero m] (X : Fin m → Array4 K) :=
  arrayCharge (directSum X) - Finset.univ.sup' Finset.univ_nonempty (fun i => arrayCharge (X i))

def wireTensor (K : Type) [Field K] (m n : ℕ) (a b : Fin m) (c d : Fin n) : K :=
  if a = b ∧ c = d then 1 else 0

def turnedWire (K : Type) [Field K] (n : ℕ) := turnArray (wireTensor K n n)

def WireArray {K : Type} [Field K] (d : ℕ) (T : Array4 K) : Prop :=
  ∃ i j : ℕ, ((i=d ∧ j=d) ∨ (i=d ∧ j=1) ∨ (i=1 ∧ j=d)) ∧
    (T = pack (wireTensor K i j) ∨ T = pack (turnArray (wireTensor K i j)))

noncomputable def arraySpectralDefect {K : Type} [Field K] {m : ℕ} [NeZero m] (T : Fin m → Array4 K) : ℝ :=
  squarePrice (logProfile (directSum T)) - 2*log (∑ j, spectralRate (logProfile (T j)))

def arraySpectralValues (K : Type) [Field K] (d : ℕ) : Set ℝ :=
  {v | ∃ (m : ℕ) (h : NeZero m) (T : Fin m → Array4 K),
    (∀ j, ValidArray d (T j)) ∧ @arraySpectralDefect K _ m h T = v}

/-! ## The six-cut cone -/

/-- The additive form also applies to integer bit counts. -/
def Triangle {R : Type} [LE R] [Add R] (a b r : R) := a ≤ b+r ∧ b ≤ a+r ∧ r ≤ a+b

def Region {R : Type} [LE R] [Add R] (x : Fin 6 → R) :=
  Triangle (x 0) (x 1) (x 4) ∧ Triangle (x 2) (x 3) (x 4) ∧
  Triangle (x 1) (x 2) (x 5) ∧ Triangle (x 3) (x 0) (x 5) ∧
  x 0 ≤ x 4+x 5 ∧ x 1 ≤ x 4+x 5 ∧ x 2 ≤ x 4+x 5 ∧ x 3 ≤ x 4+x 5

def Cone (x : CutProfile) := (∀ i, 0 ≤ x i) ∧ Region x

def BoundedCone (L : ℝ) (x : CutProfile) :=
  Cone x ∧ x 0 ≤ L ∧ x 1 ≤ L ∧ x 2 ≤ L ∧ x 3 ≤ L

theorem face_iff_triangle (a b r : ℝ) : Face a b r ↔ Triangle a b r := by
  rw [Face, abs_le, Triangle]
  constructor
  · rintro ⟨⟨h, k⟩, l⟩
    exact ⟨by linarith, by linarith, l⟩
  rintro ⟨h, k, l⟩
  exact ⟨⟨by linarith, by linarith⟩, l⟩

abbrev Bounds (a b r : ℕ) : Prop := a ≤ b*r ∧ b ≤ a*r ∧ r ≤ a*b

abbrev Ranks := Fin 6 → ℕ

def Realized (K : Type) [Field K] (p : Ranks) : Prop :=
  ∃ (A B C D : Type) (a : Fintype A) (b : Fintype B) (c : Fintype C) (d : Fintype D)
    (X : A → B → C → D → K), @rawRanks K A B C D _ a b c d X = p

/-! ## Spectral support and the limiting value -/

namespace Support

noncomputable def z (L : ℝ) := exp (L/2)

noncomputable def eta (L : ℝ) := z L + 1 + 1/z L

noncomputable def M (L : ℝ) := (exp L + 1/exp L)/2

noncomputable def D (L : ℝ) := eta L + M L

noncomputable def leftMean (x : CutProfile) := (exp (x 0)+exp (x 1)+exp (x 2)+exp (x 3))/4

noncomputable def rightMean (x : CutProfile) := (exp (x 4)+exp (x 5))/2

noncomputable def N (L : ℝ) := (z L+1/z L)/2

noncomputable def X (L : ℝ) := 2*s*D L/eta L

noncomputable def Y (L : ℝ) := t*D L

noncomputable def bound (L : ℝ) := 4*s*log (X L)+2*t*log (Y L)

def Supported (L : ℝ) (x : CutProfile) : Prop :=
  (∀ i, ∃ n : ℕ, exp (x i) = n) ∧ eta L*leftMean x+rightMean x ≤ D L*spectralRate x

def menu (L : ℝ) : Set ℝ :=
  {v | ∃ m : ℕ, 3 ≤ m ∧ ∃ w : Fin m → CutProfile, (∀ j, FullWire L (w j)) ∧ spectralDefect w = v}

end Support

open Support

noncomputable def supremumCeiling (d : ℕ) := bound (log d)

/-! ## Matrix factorizations and pure tags -/

def purePairs {A B E F : Type} : (A × B ⊕ E × F) → ((A ⊕ E) × (B ⊕ F))
  | .inl (a,b) => (.inl a, .inl b)
  | .inr (e,f) => (.inr e, .inr f)

def pureTriples {B C D F G H : Type} :
    (B × C × D ⊕ F × G × H) → ((B ⊕ F) × (C ⊕ G) × (D ⊕ H))
  | .inl (b,c,d) => (.inl b, .inl c, .inl d)
  | .inr (f,g,h) => (.inr f, .inr g, .inr h)

def SplitFactorization {K m n : Type} [Field K] [Fintype m] [Fintype n] (X : Matrix m n K)
    (r : Type) [Fintype r] [DecidableEq r] : Prop :=
  ∃ (A : Matrix m r K) (B : Matrix r n K) (C : Matrix r m K) (D : Matrix n r K),
    X = A * B ∧ C * A = 1 ∧ B * D = 1

end SquareCutRank

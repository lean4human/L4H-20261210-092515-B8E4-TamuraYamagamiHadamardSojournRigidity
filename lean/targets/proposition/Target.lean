import Mathlib

open scoped Matrix BigOperators

/- The path definitions follow TrureTuring's HadamardSojournRigidity.lean. -/
private abbrev HadamardSojournCoin := Matrix (Fin 2) (Fin 2) ℂ

private def hadamardSojournDirection (right : Bool) : Fin 2 := if right then 1 else 0

private def hadamardSojournDisplacement (right : Bool) : ℤ := if right then 1 else -1

private noncomputable def hadamardSojournStep (U : HadamardSojournCoin) (right : Bool) :
    HadamardSojournCoin :=
  fun i j => if i = hadamardSojournDirection right then U i j else 0

/-- The operator for the first move is the rightmost factor. -/
private noncomputable def hadamardSojournWordOperator
    (U : HadamardSojournCoin) : List Bool → HadamardSojournCoin
  | [] => 1
  | right :: rest => hadamardSojournWordOperator U rest * hadamardSojournStep U right

/-- At the origin the next move assigns the interval to a side. -/
private def hadamardSojournPositiveIntervals (x : ℤ) : List Bool → ℕ
  | [] => 0
  | right :: rest =>
    (if 0 < x ∨ (x = 0 ∧ right = true) then 1 else 0) +
      hadamardSojournPositiveIntervals (x + hadamardSojournDisplacement right) rest

private def hadamardSojournWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (hadamardSojournWords n).map (false :: ·) ++
    (hadamardSojournWords n).map (true :: ·)

private def hadamardSojournReturningWords (n k : ℕ) : List (List Bool) :=
  (hadamardSojournWords n).filter fun w =>
    decide ((w.map hadamardSojournDisplacement).sum = 0 ∧
      hadamardSojournPositiveIntervals 0 w = k)

/-- Coherent sum of the operators of return paths with the given count. -/
private noncomputable def hadamardSojournAmplitude
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((hadamardSojournReturningWords n k).map (hadamardSojournWordOperator U)).sum

private noncomputable def hadamardSojournNormSquared (v : Fin 2 → ℂ) : ℝ :=
  ∑ i, Complex.normSq (v i)

private noncomputable def hadamardSojournWeight
    (U : Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 2 → ℂ) (n k : ℕ) : ℝ :=
  hadamardSojournNormSquared (hadamardSojournAmplitude U n k *ᵥ φ)

/-- At time 4m the total weight is positive and the law is uniform on the
positive even counts strictly below 4m, with zero mass elsewhere. -/
private def hadamardSojournExactUniform
    (U : Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 2 → ℂ) (m : ℕ) : Prop :=
  let total := ∑ j ∈ Finset.range (4 * m + 1), hadamardSojournWeight U φ (4 * m) j
  0 < total ∧ ∀ k : ℕ,
    hadamardSojournWeight U φ (4 * m) k / total =
      if 0 < k ∧ k < 4 * m ∧ Even k then 1 / (2 * (m : ℝ) - 1) else 0

/-- Fixed direction basis formulation of arXiv:2609.05033v1, §5, p. 17. -/
def wishpool_target_prop : Prop :=
  ∀ (U : Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 2 → ℂ),
    Uᴴ * U = 1 →
    (∑ i, Complex.normSq (φ i)) = 1 →
    (hadamardSojournExactUniform U φ 2 ↔ ∀ i j, ‖U i j‖ = 1 / Real.sqrt 2) ∧
      ((∀ i j, ‖U i j‖ = 1 / Real.sqrt 2) ↔
        ∀ m : ℕ, 1 ≤ m → hadamardSojournExactUniform U φ m)

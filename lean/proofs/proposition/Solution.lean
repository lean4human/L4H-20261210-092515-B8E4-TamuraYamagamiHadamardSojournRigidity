-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Quantum.Walks.HadamardSojournRigidity

open private hadamardSojournDisplacement hadamardSojournStep hadamardSojournWordOperator
  hadamardSojournPositiveIntervals hadamardSojournWords hadamardSojournReturningWords
  hadamardSojournAmplitude hadamardSojournWeight hadamardSojournExactUniform from Target

open private step displacement wordOperator positiveIntervals words returningWords
  from D5.S3.Quantum.Walks.HadamardSojournRigidity

private theorem displacement_eq : hadamardSojournDisplacement = displacement := rfl

private theorem step_eq : hadamardSojournStep = step := rfl

private theorem wordOperator_eq : hadamardSojournWordOperator = wordOperator := by
  funext U w
  induction w with
  | nil => rfl
  | cons right rest ih =>
    simp only [hadamardSojournWordOperator, wordOperator, ih, step_eq]

private theorem positiveIntervals_eq :
    hadamardSojournPositiveIntervals = positiveIntervals := by
  funext x w
  induction w generalizing x with
  | nil => rfl
  | cons right rest ih =>
    simp only [hadamardSojournPositiveIntervals, positiveIntervals, ih, displacement_eq]

private theorem words_eq : hadamardSojournWords = words := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [hadamardSojournWords, words, ih]

private theorem returningWords_eq : hadamardSojournReturningWords = returningWords := by
  funext n k
  unfold hadamardSojournReturningWords returningWords
  rw [words_eq, positiveIntervals_eq, displacement_eq]

private theorem amplitude_eq :
    hadamardSojournAmplitude = D5.S3.Quantum.Walks.HadamardSojournRigidity.amplitude := by
  funext U n k
  unfold hadamardSojournAmplitude D5.S3.Quantum.Walks.HadamardSojournRigidity.amplitude
  rw [returningWords_eq, wordOperator_eq]

private theorem weight_eq :
    hadamardSojournWeight = D5.S3.Quantum.Walks.HadamardSojournRigidity.weight := by
  funext U φ n k
  unfold hadamardSojournWeight D5.S3.Quantum.Walks.HadamardSojournRigidity.weight
  rw [amplitude_eq]
  rfl

private theorem exactUniform_eq :
    hadamardSojournExactUniform = D5.S3.Quantum.Walks.HadamardSojournRigidity.exactUniform := by
  funext U φ m
  unfold hadamardSojournExactUniform D5.S3.Quantum.Walks.HadamardSojournRigidity.exactUniform
  rw [weight_eq]

theorem wishpool_solution : wishpool_target_prop := by
  intro U φ hU hφ
  rw [exactUniform_eq]
  exact D5.S3.Quantum.Walks.HadamardSojournRigidity.exactUniform_rigidity U φ hU hφ

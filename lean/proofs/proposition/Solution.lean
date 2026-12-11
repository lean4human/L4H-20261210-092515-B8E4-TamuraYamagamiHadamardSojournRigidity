-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Quantum.Walks.HadamardSojournRigidity

open D5.S3.Quantum.Walks.HadamardSojournRigidity (exactUniform exactUniform_rigidity)

private theorem transferExactUniformRigidity
    (upstream : ℕ → Prop) {target : ℕ → Prop} {balanced : Prop}
    (sameLaw : ∀ m, target m = upstream m)
    (rigidity : (upstream 2 ↔ balanced) ∧ (balanced ↔ ∀ m : ℕ, 1 ≤ m → upstream m)) :
    (target 2 ↔ balanced) ∧ (balanced ↔ ∀ m : ℕ, 1 ≤ m → target m) := by
  rw [funext sameLaw]
  exact rigidity

theorem wishpool_solution : wishpool_target_prop := by
  intro U φ hU hφ
  apply transferExactUniformRigidity (exactUniform U φ)
  · -- Compare the return-path definitions with the time parameter still symbolic.
    intro m
    rfl
  · exact exactUniform_rigidity U φ hU hφ

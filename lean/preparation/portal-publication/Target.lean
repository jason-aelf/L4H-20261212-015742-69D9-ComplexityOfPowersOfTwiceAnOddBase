import Mathlib

inductive ZhangLComplexityRepresentation (l : ℕ) : ℕ → ℕ → Prop where
  | leaf : ZhangLComplexityRepresentation l l 1
  | add {a b i j : ℕ} :
      ZhangLComplexityRepresentation l a i →
      ZhangLComplexityRepresentation l b j →
      ZhangLComplexityRepresentation l (a + b) (i + j)
  | mul {a b i j : ℕ} :
      ZhangLComplexityRepresentation l a i →
      ZhangLComplexityRepresentation l b j →
      ZhangLComplexityRepresentation l (a * b) (i + j)

def wishpool_target_prop : Prop :=
  ∀ l : ℕ, 0 < l → ¬ (2 ∣ l) →
    let complexity : ℕ → ℕ := fun n =>
      sInf {k : ℕ | ZhangLComplexityRepresentation l n k}
    (∀ r : ℕ, 1 ≤ r → complexity ((2 * l) ^ r) = 2 * r) ∧
      (1 < l → ∀ m r : ℕ, 1 ≤ r →
        complexity (l ^ m * (2 * l) ^ r) = m + 2 * r)

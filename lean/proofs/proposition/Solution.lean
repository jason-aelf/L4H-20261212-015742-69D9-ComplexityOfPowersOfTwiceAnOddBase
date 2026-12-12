import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have baseLeaf : ZhangLComplexityRepresentation 7 7 1 := .leaf
  have sq : ZhangLComplexityRepresentation 7 49 2 := .mul baseLeaf baseLeaf
  have sum : ZhangLComplexityRepresentation 7 56 3 := .add sq baseLeaf
  have repr : ZhangLComplexityRepresentation 7 2744 5 := .mul sq sum
  have lower := Nat.sInf_le (show 5 ∈ {k | ZhangLComplexityRepresentation 7 2744 k} from repr)
  have predicted := (h 7 (by decide) (by decide)).1 3 (by decide)
  change sInf {k | ZhangLComplexityRepresentation 7 2744 k} = 6 at predicted
  rw [predicted] at lower
  exact (by decide : ¬ (6 : ℕ) ≤ 5) lower

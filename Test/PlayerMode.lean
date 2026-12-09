import Game
import GameServer

/-! The real player runner at strict difficulty: theorem tools must be unlocked,
and the player receives the exercise goal rather than the instructor proof. -/
Runner "MyGame" "GaussCitadel" 4 (difficulty := 2) (inventory := []) := by
  apply gauss_diagonal

-- Issue #2: rewrite an unapplied curve in the real strict player goal.
Runner "MyGame" "CurveNavigator" 5 (difficulty := 2) (inventory := []) := by
  rw [circle]
  have result : unitTangent circle 0 = (![0,1,0] : Vec) ∧ curvature circle 0 = 1 := by
    have vel (s : ℝ) : velocity circle s = (![-Real.sin s,Real.cos s,0] : Vec) := by
      have coordinates (t : ℝ) : circle t = (![Real.cos t,Real.sin t,0] : Vec) := by rfl
      rw [velocity_congr coordinates, velocity_components]
      apply vector_eq
      · norm_num
      · norm_num
      · norm_num
    have acc : velocity (velocity circle) 0 = (![-1,0,0] : Vec) := by
      rw [velocity_congr vel, velocity_components]
      apply vector_eq
      · norm_num [deriv_neg]
      · norm_num [deriv_neg]
      · norm_num [deriv_neg]
    have sp : speed circle 0 = 1 := by
      rw [speed, vel 0]
      norm_num [length, lengthSq, dot]
    constructor
    · rw [unitTangent, sp, vel 0]
      apply vector_eq
      · norm_num
      · norm_num
      · norm_num
    · rw [curvature, sp, vel 0, acc]
      norm_num [length, lengthSq, dot, cross]
  exact result

-- Issue #2: rewrite an unapplied curve in the real strict player goal.
Runner "MyGame" "CurveNavigator" 6 (difficulty := 2) (inventory := []) := by
  rw [helix]
  have result : helix 0 = (![1,0,0] : Vec) ∧ velocity helix t = (![-Real.sin t, Real.cos t, 1] : Vec) ∧ lengthSq (velocity helix t) = 2 := by
    have vel (s : ℝ) : velocity helix s = (![-Real.sin s,Real.cos s,1] : Vec) := by
      have coordinates (t : ℝ) : helix t = (![Real.cos t,Real.sin t,t] : Vec) := by rfl
      rw [velocity_congr coordinates, velocity_components]
      apply vector_eq
      · norm_num
      · norm_num
      · norm_num
    constructor
    · apply vector_eq
      · norm_num [helix]
      · norm_num [helix]
      · norm_num [helix]
    · constructor
      · exact vel t
      · rw [vel t]
        norm_num [lengthSq, dot]
        linarith [Real.sin_sq_add_cos_sq t]
  exact result

import Target
import PathSmall
import PathExceptions
import Path3
import Path4
import Path5
import Path6
import Path8
import Path9
import Path11
import Path12
import Path13
import Path14
import Path15
import Path16
import Path17
import Path18
import Path19
import Path20
import Path21
import Path22
import Path23
import Path24
import Path25

def pathGenusTable : Fin 25 → ℕ := ![0, 0, 0, 0, 0, 0, 1, 1, 2, 3, 3, 5, 6, 7, 9, 11, 13, 15, 17, 20, 23, 25, 28, 32, 35]

theorem pathGenus_minimum (k : Fin 25) : pathCoMinimum (k.val + 1) (pathGenusTable k) := by
  fin_cases k
  · exact path_minimum_of_no_edges (by decide)
  · exact path_minimum_of_no_edges (by decide)
  · exact Path3.minimum
  · exact Path4.minimum
  · exact Path5.minimum
  · exact Path6.minimum
  · exact PathExceptions.minimumSeven
  · exact Path8.minimum
  · exact Path9.minimum
  · exact PathExceptions.minimumTen
  · exact Path11.minimum
  · exact Path12.minimum
  · exact Path13.minimum
  · exact Path14.minimum
  · exact Path15.minimum
  · exact Path16.minimum
  · exact Path17.minimum
  · exact Path18.minimum
  · exact Path19.minimum
  · exact Path20.minimum
  · exact Path21.minimum
  · exact Path22.minimum
  · exact Path23.minimum
  · exact Path24.minimum
  · exact Path25.minimum

theorem pathGenus_ceiling_exceptions : ∀ k : Fin 25,
    ((pathGenusTable k : ℤ) ≠ pathCoEuler (k.val + 1) ↔ k.val + 1 ∈ [1, 7, 10]) := by
  decide +kernel

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨pathGenusTable, by decide +kernel, ?_⟩
  intro k
  exact ⟨pathGenus_minimum k, pathGenus_ceiling_exceptions k⟩

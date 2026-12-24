import Path7
import Path10
import PathTriangles
import PathSmallSearch

namespace PathExceptions

theorem minimumSeven : pathCoMinimum 7 1 := by
  refine ⟨Path7.realizes, ?_⟩
  rintro g ⟨s, hs, equation⟩
  rw [Path7.arcCount, path_connected (by decide)] at equation
  have bound := path_face_count_bound (by decide) hs (path_rotation_moves (by decide) hs)
  rw [Path7.arcCount] at bound
  by_contra! lt
  have triangles : 3 * pathCoFaces 7 s = Nat.card (pathCoArc 7) := by
    rw [Path7.arcCount]
    omega
  exact PathSmallSearch.impossibleSeven hs (path_triangular_of_card (by decide) hs triangles)

theorem minimumTen : pathCoMinimum 10 3 := by
  refine ⟨Path10.realizes, ?_⟩
  rintro g ⟨s, hs, equation⟩
  rw [Path10.arcCount, path_connected (by decide)] at equation
  have bound := path_face_count_bound (by decide) hs (path_rotation_moves (by decide) hs)
  rw [Path10.arcCount] at bound
  by_contra! lt
  have triangles : 3 * pathCoFaces 10 s = Nat.card (pathCoArc 10) := by
    rw [Path10.arcCount]
    omega
  exact PathSmallSearch.impossibleTen hs (path_triangular_of_card (by decide) hs triangles)

end PathExceptions

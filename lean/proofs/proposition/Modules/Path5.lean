import PathPacked




namespace Path5

open Equiv Function

def table : Fin 5 → Fin 5 → Fin 5 := packedTable (Array.mk [0x2004003001000, 0x3004002001000, 0x3002001004, 0x4003002000001, 0x4003000002001])
def inverse : Fin 5 → Fin 5 → Fin 5 := packedTable (Array.mk [0x3002004001000, 0x3004002001000, 0x3002001004, 0x4003002000001, 0x4003001000002])
def distances : Fin 5 → Fin 5 → ℕ := lookupCell (Array.mk [0x2001000000000, 0x1000000000000, 0x1, 0x1, 0x2001])
def root : Fin 5 → Fin 5 := ![2, 3, 4, 1, 2]

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ pathCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, pathCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : pathCoRotation 5 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 5) : Fin 3 :=
  ⟨lookupCell (Array.mk [0x2001000000000, 0x1002000000000, 0x1, 0x1002, 0x1002000]) i j % 3,by omega⟩
def faceWalkTable : Fin 5 → Fin 5 → ℕ := lookupCell (Array.mk [0x0, 0x2002000000000, 0x1000000000004, 0x1003, 0x3001002])
def faceRepTable : Fin 3 → Fin 5 × Fin 5 := ![(0,2), (0,3), (0,4)]
def faceCode (d : pathCoArc 5) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : pathCoArc 5) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 3) : pathCoArc 5 :=
  ⟨faceRepTable i, (show ∀ a, pathCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : pathCoArc 5) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : pathCoArc 5) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : pathCoArc 5 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 3 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, pathCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, pathCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem arcCount : Nat.card (pathCoArc 5) = 12 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem realizes : pathCoRealizes 5 0 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold pathCoFaces
  rw [faceCount,path_no_isolated (by omega),path_connected (by omega),arcCount]
  norm_num

theorem minimum : pathCoMinimum 5 0 := by
  refine ⟨realizes,?_⟩
  rintro j ⟨s, hs, eq⟩
  rw [arcCount, path_connected (by omega)] at eq
  have bound := path_face_count_bound (by omega) hs (path_rotation_moves (by omega) hs)
  rw [arcCount] at bound
  omega

end Path5

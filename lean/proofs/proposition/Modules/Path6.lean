import PathPacked




namespace Path6

open Equiv Function

def table : Fin 6 → Fin 6 → Fin 6 := packedTable (Array.mk [0x3002004005001000, 0x4003005002001000, 0x5003002001004, 0x1004003002000005, 0x5004003000002001, 0x5004000001003002])
def inverse : Fin 6 → Fin 6 → Fin 6 := packedTable (Array.mk [0x2003005004001000, 0x3005004002001000, 0x4000003002001005, 0x4003002005001, 0x5004003001000002, 0x5004001000002003])
def distances : Fin 6 → Fin 6 → ℕ := lookupCell (Array.mk [0x2000003001000000, 0x1002000000000, 0x1000000000000002, 0x1002, 0x2001, 0x2003001])
def root : Fin 6 → Fin 6 := ![4, 5, 4, 5, 2, 3]

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ pathCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, pathCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : pathCoRotation 6 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 6) : Fin 6 :=
  ⟨lookupCell (Array.mk [0x3002001000000000, 0x5004002000000000, 0x4000000000000003, 0x1000000000005002, 0x4002000, 0x5003004001]) i j % 6,by omega⟩
def faceWalkTable : Fin 6 → Fin 6 → ℕ := lookupCell (Array.mk [0x0, 0x2000000000, 0x2001000000000002, 0x1000000000002003, 0x1001002, 0x1001003002])
def faceRepTable : Fin 6 → Fin 6 × Fin 6 := ![(0,2), (0,3), (0,4), (0,5), (1,4), (1,5)]
def faceCode (d : pathCoArc 6) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : pathCoArc 6) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 6) : pathCoArc 6 :=
  ⟨faceRepTable i, (show ∀ a, pathCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 6 × Fin 6) : Fin 6 × Fin 6 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : pathCoArc 6) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : pathCoArc 6) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : pathCoArc 6 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 6 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, pathCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, pathCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem arcCount : Nat.card (pathCoArc 6) = 20 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem realizes : pathCoRealizes 6 0 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold pathCoFaces
  rw [faceCount,path_no_isolated (by omega),path_connected (by omega),arcCount]
  norm_num

theorem minimum : pathCoMinimum 6 0 := by
  refine ⟨realizes,?_⟩
  rintro j ⟨s, hs, eq⟩
  rw [arcCount, path_connected (by omega)] at eq
  have bound := path_face_count_bound (by omega) hs (path_rotation_moves (by omega) hs)
  rw [arcCount] at bound
  omega

end Path6

import PathPacked




namespace Path8

open Equiv Function

def table : Fin 8 → Fin 8 → Fin 8 := packedTable (Array.mk [0x6003007002004005001000, 0x5004003007006002001000, 0x5007000006003002001004, 0x1007004003002005006, 0x1002005004003000006007, 0x3006005004001007000002, 0x7006005001000004003002, 0x7006002003005000004001])
def inverse : Fin 8 → Fin 8 → Fin 8 := packedTable (Array.mk [0x5007002003006004001000, 0x4003007006005002001000, 0x6004007000003002001005, 0x5000001004003002006007, 0x1005004003006007002, 0x2006005004007000003001, 0x7006005002001000004003, 0x7006003001004005000002])
def distances : Fin 8 → Fin 8 → ℕ := lookupCell (Array.mk [0x5000004002001003000000, 0x4002000003001000000000, 0x1000002004000000000003, 0x2004000000000003001, 0x2004000000000000003001, 0x1000000000002000003004, 0x2004001003, 0x2000001003005004])
def root : Fin 8 → Fin 8 := ![6, 5, 6, 7, 2, 2, 4, 4]

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ pathCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, pathCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : pathCoRotation 8 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 8) : Fin 13 :=
  ⟨lookupCell (Array.mk [0x5004003002001000000000, 0x9008005007006000000000, 0x400b00a000000000000003, 0xc001006000000000008002, 0x200700000000000b009000, 0xa00000000000c003006005, 0xb008004007001, 0xc00900200a005004]) i j % 13,by omega⟩
def faceWalkTable : Fin 8 → Fin 8 → ℕ := lookupCell (Array.mk [0x0, 0x2000000000000000, 0x2000000001000000000002, 0x1001000000000002003, 0x1001000000000002002002, 0x1000000000002001002003, 0x1001001002002, 0x1001002002001003])
def faceRepTable : Fin 13 → Fin 8 × Fin 8 := ![(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,3), (1,4), (1,6), (1,7), (2,5), (2,6), (3,7)]
def faceCode (d : pathCoArc 8) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : pathCoArc 8) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 13) : pathCoArc 8 :=
  ⟨faceRepTable i, (show ∀ a, pathCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : pathCoArc 8) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : pathCoArc 8) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : pathCoArc 8 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 13 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, pathCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, pathCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem arcCount : Nat.card (pathCoArc 8) = 42 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem realizes : pathCoRealizes 8 1 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold pathCoFaces
  rw [faceCount,path_no_isolated (by omega),path_connected (by omega),arcCount]
  norm_num

theorem minimum : pathCoMinimum 8 1 := by
  refine ⟨realizes,?_⟩
  rintro j ⟨s, hs, eq⟩
  rw [arcCount, path_connected (by omega)] at eq
  have bound := path_face_count_bound (by omega) hs (path_rotation_moves (by omega) hs)
  rw [arcCount] at bound
  omega

end Path8

import PathPacked




namespace Path9

open Equiv Function

def table : Fin 9 → Fin 9 → Fin 9 := packedTable (Array.mk [0x7002005003006008004001000, 0x5004003006008007002001000, 0x6005004008000003002001007, 0x1008007004003002006005, 0x2008000005004003006007001, 0x2003006005004000007008001, 0x3007006005002001008000004, 0x8007006002001005000003004, 0x8007002001000006005004003])
def inverse : Fin 9 → Fin 9 → Fin 9 := packedTable (Array.mk [0x3008004006002005007001000, 0x4003005008007006002001000, 0x5000008007006003002001004, 0x6005001000004003002007008, 0x7001002005004003008000006, 0x1002006005004007008000003, 0x2007006005000008004003001, 0x8007006003000001005004002, 0x8007003002001000006005004])
def distances : Fin 9 → Fin 9 → ℕ := lookupCell (Array.mk [0x4005001002000003006000000, 0x4002001005003000000000, 0x4002005003000000000000001, 0x3000002005000000000001004, 0x2001004000000000003000005, 0x5001000000000002000004003, 0x4000000000002005003000001, 0x1004000002005003, 0x2004006001003005000])
def root : Fin 9 → Fin 9 := ![4, 8, 4, 7, 1, 2, 1, 3, 0]

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ pathCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, pathCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : pathCoRotation 9 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 9) : Fin 17 :=
  ⟨lookupCell (Array.mk [0x6005004003002001000000000, 0x200a003009008007000000000, 0xe00000d00c00b000000000002, 0x1000f00700100000000000a006, 0x500800b000000000002002004, 0x900c00000000000f00e003001, 0xd00000000000401000b007003, 0xf00500a00c008000, 0x1000e00200600d009005]) i j % 17,by omega⟩
def faceWalkTable : Fin 9 → Fin 9 → ℕ := lookupCell (Array.mk [0x0, 0x2000002000000000000000000, 0x1000000000000000000005, 0x1001000000000002002, 0x2001001000000000004001002, 0x1001000000000002002001002, 0x1000000000001002002002003, 0x1001001002002002, 0x1001003001002002003])
def faceRepTable : Fin 17 → Fin 9 × Fin 9 := ![(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (1,3), (1,4), (1,5), (1,7), (2,4), (2,5), (2,6), (2,8), (3,7), (3,8)]
def faceCode (d : pathCoArc 9) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : pathCoArc 9) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 17) : pathCoArc 9 :=
  ⟨faceRepTable i, (show ∀ a, pathCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 9 × Fin 9) : Fin 9 × Fin 9 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : pathCoArc 9) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : pathCoArc 9) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : pathCoArc 9 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 17 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, pathCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, pathCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem arcCount : Nat.card (pathCoArc 9) = 56 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem realizes : pathCoRealizes 9 2 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold pathCoFaces
  rw [faceCount,path_no_isolated (by omega),path_connected (by omega),arcCount]
  norm_num

theorem minimum : pathCoMinimum 9 2 := by
  refine ⟨realizes,?_⟩
  rintro j ⟨s, hs, eq⟩
  rw [arcCount, path_connected (by omega)] at eq
  have bound := path_face_count_bound (by omega) hs (path_rotation_moves (by omega) hs)
  rw [arcCount] at bound
  omega

end Path9

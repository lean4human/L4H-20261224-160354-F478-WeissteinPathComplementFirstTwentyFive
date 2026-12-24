import PathPacked




namespace Path11

open Equiv Function

def table : Fin 11 → Fin 11 → Fin 11 := packedTable (Array.mk [0x200400500900300700a008006001000, 0x700500400300a008006009002001000, 0x500700600400000900800300200100a, 0x800100000500900a004003002007006, 0x600200a001005004003007008009, 0x300200100000600500400700a009008, 0x100300a007006005009000008004002, 0x400000800700600300200100900a005, 0x600900800700200000100a004005003, 0xa009008002004001000006005003007, 0xa009003001008002007005000006004])
def inverse : Fin 11 → Fin 11 → Fin 11 := packedTable (Array.mk [0x400700300500200800900600a001000, 0x600300500a004009008007002001000, 0x500400900800a007003002001006, 0x500600a001000007004003002009008, 0x700000100200900500400300800600a, 0x200100000300600500400a009008007, 0x800400200700600500100900000a003, 0x100200800700600000a005004003009, 0x300900800700a001002000006004005, 0xa009008000003002006001007005004, 0xa009006004001003000008005007002])
def distances : Fin 11 → Fin 11 → ℕ := lookupCell (Array.mk [0x8006003005001004007002000000000, 0x6001003007005002004000000000000, 0x1003006004007002005000000000000, 0x6002007004001005000000000003000, 0x7001004006002000000000005003000, 0x5003001007000000000006004002000, 0x3006002000000000005007001004000, 0x4007000000000001005002006003000, 0x2000000000003007005001004006000, 0x1006003007005002004000, 0x5002004007001006008003000])
def root : Fin 11 → Fin 11 := ![2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ pathCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, pathCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : pathCoRotation 11 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 11) : Fin 30 :=
  ⟨lookupCell (Array.mk [0x8007006005004003002001000000000, 0x1000f00e00d00c00b00a009000000000, 0x16015014013012011000000000004, 0x1a01901800900101700000000000f006, 0x1c00200a01101b00000000001500c008, 0x1200b00301700000000001a01600e005, 0x1d01b01300000000000c019004010001, 0xd01400000000000501c017011009007, 0x1800000000001d00e01500601300a003, 0x701901601b00f01400b002, 0x1d01c01001a00801801200d000]) i j % 30,by omega⟩
def faceWalkTable : Fin 11 → Fin 11 → ℕ := lookupCell (Array.mk [0x0, 0x0, 0x1000000000000000000000000000002, 0x1001000000000000002002, 0x1001001000000000000002002002, 0x1001001001000000000002002002002, 0x1001000000000001002001002002, 0x1001000000000001002002002002002, 0x1000000000002001001001002002002, 0x1001001002001002002002, 0x1001001001001002002002002])
def faceRepTable : Fin 30 → Fin 11 × Fin 11 := ![(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (3,5), (3,8), (3,9), (3,10), (4,6), (4,10), (6,10)]
def faceCode (d : pathCoArc 11) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : pathCoArc 11) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 30) : pathCoArc 11 :=
  ⟨faceRepTable i, (show ∀ a, pathCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 11 × Fin 11) : Fin 11 × Fin 11 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : pathCoArc 11) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : pathCoArc 11) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : pathCoArc 11 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 30 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, pathCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, pathCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem arcCount : Nat.card (pathCoArc 11) = 90 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem realizes : pathCoRealizes 11 3 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold pathCoFaces
  rw [faceCount,path_no_isolated (by omega),path_connected (by omega),arcCount]
  norm_num

theorem minimum : pathCoMinimum 11 3 := by
  refine ⟨realizes,?_⟩
  rintro j ⟨s, hs, eq⟩
  rw [arcCount, path_connected (by omega)] at eq
  have bound := path_face_count_bound (by omega) hs (path_rotation_moves (by omega) hs)
  rw [arcCount] at bound
  omega

end Path11

import PathPacked




namespace Path14

open Equiv Function

def table : Fin 14 → Fin 14 → Fin 14 := packedTable (Array.mk [0x800700300500400b00200c00900d00600a001000, 0xa00900800400d00500300b00700600c002001000, 0xb00600400000500c00900d00800a003002001007, 0x900100500800600d00a00000c00400300200700b, 0x800700200c00600d00100500400300b00a009, 0x700300d00c00000200100600500400b00900800a, 0x200000100d00b00a00700600500800900c004003, 0x400a00900300200800700600d00b00100000500c, 0x300200000600900800700400100c00a00500b00d, 0x100400600a00900800b00300200000d00700c005, 0x600500b00a00900300c00800000100700400d002, 0x500c00b00a00700100400900300200000d006008, 0xd00c00b00700100400000200a009005008003006, 0xd00c00200100300000500a00b007008006009004])
def inverse : Fin 14 → Fin 14 → Fin 14 := packedTable (Array.mk [0x400600800200500d00c00300a00900b007001000, 0x900300600d00c00b00500400800a007002001000, 0x600800d00400700500000c00900b00300200100a, 0x800500000700d00a00100900b00400300200c006, 0x700900200100000c00b00800500400300a00600d, 0xb00a00300000200100d00600500400c008007009, 0xa00200900800300400700600500100000d00b00c, 0x500000400c00b00800700600100d00a009003002, 0x400100300900800700a00200600d00c00500b, 0x300100700a00900800200b00000c00600500d004, 0x100700b00a00900600300d00c002008000004005, 0x200c00b00a00600000900100d007005004008003, 0xd00c00b00500400200a000003008001006009007, 0xd00c00500600100300400200700000900b00a008])
def distances : Fin 14 → Fin 14 → ℕ := lookupCell (Array.mk [0x500a00700100300600b009002004008000000000, 0x300100700400200800a006009005000000000000, 0x700500800a002004001006003009000000000000, 0x800300100600900700500a002000000000004000, 0xa002008006001003009004000000000007005000, 0x500200400100a008006000000000003009007000, 0x800a003007002006000000000005001009004000, 0x600100800200900000000000500700300a004000, 0x100600a003000000000004008005002007009000, 0x700900400000000000300500100a006002008000, 0x400900000000000600800500a002007001003000, 0x800000000000400100500300900600a007002000, 0x900500300a001008004007002006000, 0x400700900b00200600300100a005008000])
def root : Fin 14 → Fin 14 := ![2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ pathCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, pathCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : pathCoRotation 14 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 14) : Fin 52 :=
  ⟨lookupCell (Array.mk [0xb00a009008007006005004003002001000000000, 0x1601501401301201101000f00e00d00c000000000, 0x1f01e01d01c01b01a000019018017000000000008, 0x2602500102402302200c021020000000000015004, 0x2b02a01700d00202902802700000000001c00f00b, 0x2e02d02000301800e02c00000000002501a010007, 0x3101903002f02102700000000000f00401f01400a, 0x2c00502803303200000000001002b02401b00c000, 0x602901102200000000002f01a02702601e00e009, 0x2301203200000000001b03000702a021018016002, 0x1303300000000002f02403102d01c02200800d003, 0x1d00000000003000903201402e028020017011001, 0x2d02a01e03300a025029015019012005, 0x2e03101602602b01f02c00b02301d013006]) i j % 52,by omega⟩
def faceWalkTable : Fin 14 → Fin 14 → ℕ := lookupCell (Array.mk [0x0, 0x0, 0x1000000000000000000002, 0x1000000000001000000000000000002002, 0x1001001000000000000000000002002002, 0x1001001001000000000000002002002002, 0x1000000001001000000000001001002002002, 0x1001001000000000000000001002002002002002, 0x1001001001000000000002001002002002002002, 0x1001001000000000001002001002002002002002, 0x1001000000000001001002002001002001002002, 0x1000000000001001002001002002002002002002, 0x1001001002001001002001002002002, 0x1001001001001001002001002002002002])
def faceRepTable : Fin 52 → Fin 14 × Fin 14 := ![(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,4), (2,5), (2,6), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (3,5), (3,6), (3,8), (3,9), (3,10), (3,12), (3,13), (4,6), (4,7), (4,8), (4,12), (4,13), (5,7), (5,12), (5,13), (6,10), (6,11), (6,13), (7,9), (7,10)]
def faceCode (d : pathCoArc 14) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : pathCoArc 14) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 52) : pathCoArc 14 :=
  ⟨faceRepTable i, (show ∀ a, pathCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 14 × Fin 14) : Fin 14 × Fin 14 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : pathCoArc 14) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : pathCoArc 14) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : pathCoArc 14 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 52 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, pathCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, pathCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem arcCount : Nat.card (pathCoArc 14) = 156 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem realizes : pathCoRealizes 14 7 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold pathCoFaces
  rw [faceCount,path_no_isolated (by omega),path_connected (by omega),arcCount]
  norm_num

theorem minimum : pathCoMinimum 14 7 := by
  refine ⟨realizes,?_⟩
  rintro j ⟨s, hs, eq⟩
  rw [arcCount, path_connected (by omega)] at eq
  have bound := path_face_count_bound (by omega) hs (path_rotation_moves (by omega) hs)
  rw [arcCount] at bound
  omega

end Path14

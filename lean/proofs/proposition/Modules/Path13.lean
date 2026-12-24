import PathPacked

/- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Rotation data adapted from AlbertYe2, Open Math Agents PR 185788.
   The source is licensed under the Apache License, Version 2.0. -/


namespace Path13

open Equiv Function

def table : Fin 13 → Fin 13 → Fin 13 := packedTable (Array.mk [0x200400c00b00a005003008007009006001000, 0x400700600c00500300900b00800a002001000, 0x700600800400c00b00000900a003002001005, 0xa00500100000b00900800c004003002007006, 0x600800200700100000a00500400300900c00b, 0x900100c00200000a00600500400b003008007, 0x800900400100300700600500c00000b00a002, 0xa00200500300800700600000900100c00b004, 0x200300000900800700c00100b00600a004005, 0x100000a00900800400b00c002007005006003, 0x500b00a00900200000100700600c004003008, 0xc00b00a006004001002003000008007005009, 0xc00b00300500600200400a001000008009007])
def inverse : Fin 13 → Fin 13 → Fin 13 := packedTable (Array.mk [0xa00900800300500400200700b00600c001000, 0x900500300600400b00a00800c007002001000, 0x800700400500a00c00b000009003002001006, 0x500800c00700600100000b00400300200a009, 0x100000600200b00900c00500400300a008007, 0xa00300700c00100000600500400200900b008, 0x400200100b00c00700600500a008000009003, 0x200100c00400800700600a00000900b003005, 0x600400200900800700300000100b00c00500a, 0x500600a00900800300100200700000400c00b, 0x300b00a00900000500400c002001008006007, 0xc00b00a000003002009001008005006007004, 0xc00b00500100200000800900600a007004003])
def distances : Fin 13 → Fin 13 → ℕ := lookupCell (Array.mk [0xa004009003008006001007005002000000000, 0x4008001003006009002007005000000000000, 0x3005001009002004006008000000000000007, 0x1009002005008004007000000000000003006, 0x9006001003007004000000000000002008005, 0x2006001003008000000000000005004007009, 0x9004007005000000000000008001003006002, 0x5003006000000000000007009001004002008, 0x8005000000000000007002004006009003001, 0x7000000000000003009006004002005008001, 0x4002007001006009005008003, 0x1008004002006009007003005000, 0x300100800600900200a004007000005])
def root : Fin 13 → Fin 13 := ![2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 1]

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ pathCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, pathCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : pathCoRotation 13 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 13) : Fin 43 :=
  ⟨lookupCell (Array.mk [0xa009008007006005004003002001000000000, 0x1401301201101000f00e00d00c00b000000000, 0x1c01b01a019018017016000015000000000004, 0x2102001f01e00b00101d000000000012007, 0xc00202501502402302200000000001a010005, 0x2801d02702600d003000000000000019013006, 0x2201600e02a02900000000002501e004011001, 0x1700f00a02300000000002700501f01b00b003, 0x2902401800000000001e00601002101c00d008, 0x2602a00000000001f011019023007015014009, 0x2000000000000802702502801a01201800e00a, 0x902101b02a01302401d01600f002, 0x2801401c00a02902602202001700c000]) i j % 43,by omega⟩
def faceWalkTable : Fin 13 → Fin 13 → ℕ := lookupCell (Array.mk [0x0, 0x0, 0x1000000000000002, 0x3000000000000001001000000000000002002, 0x1001000001000000000000000000002002002, 0x1000000001001000000000002002002002, 0x1001001000000000000000002002001002002, 0x1001002001000000000002001002002002002, 0x1001001000000000001001001002002002002, 0x1001000000000001001001002001002002002, 0x1000000000001001001002001001002002003, 0x1001001002001002002002002002, 0x1001001001002002002002002002004])
def faceRepTable : Fin 43 → Fin 13 × Fin 13 := ![(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (2,4), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (3,5), (3,8), (3,9), (3,10), (3,11), (4,6), (4,7), (4,8), (4,10), (5,9), (5,10), (5,12), (6,8), (6,9)]
def faceCode (d : pathCoArc 13) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : pathCoArc 13) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 43) : pathCoArc 13 :=
  ⟨faceRepTable i, (show ∀ a, pathCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 13 × Fin 13) : Fin 13 × Fin 13 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : pathCoArc 13) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : pathCoArc 13) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : pathCoArc 13 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 43 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, pathCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, pathCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem arcCount : Nat.card (pathCoArc 13) = 132 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem realizes : pathCoRealizes 13 6 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold pathCoFaces
  rw [faceCount,path_no_isolated (by omega),path_connected (by omega),arcCount]
  norm_num

theorem minimum : pathCoMinimum 13 6 := by
  refine ⟨realizes,?_⟩
  rintro j ⟨s, hs, eq⟩
  rw [arcCount, path_connected (by omega)] at eq
  have bound := path_face_count_bound (by omega) hs (path_rotation_moves (by omega) hs)
  rw [arcCount] at bound
  omega

end Path13

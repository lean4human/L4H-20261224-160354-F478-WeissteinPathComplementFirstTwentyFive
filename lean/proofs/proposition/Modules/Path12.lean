import PathPacked

/- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Rotation data adapted from xor2k, Open Math Agents PR 179837.
   The source is licensed under the Apache License, Version 2.0. -/


namespace Path12

open Equiv Function

def table : Fin 12 → Fin 12 → Fin 12 := packedTable (Array.mk [0x300800400500a00b009002007006001000, 0x700600300400500b00800900a002001000, 0x800500600a00900000700b003002001004, 0x500100700b00000800a004003002009006, 0x200700100600b00a005004003000008009, 0x900300000100200600500400b00a007008, 0x100400b00300700600500800000900a002, 0x400000200800700600100a00900500b003, 0x300200900800700400000100600b00500a, 0x600a00900800300200b000001007004005, 0xb00a009000004001002006005008003007, 0xb00a005002001000003007008004006009])
def inverse : Fin 12 → Fin 12 → Fin 12 := packedTable (Array.mk [0x600700500a00300200800900b004001000, 0x600300400500b00a007008009002001000, 0x400800700b00500900a000003002001006, 0x800500100600900000b00400300200a007, 0x700600000100a00800500400300b009002, 0x300200b00000100600500400a007008009, 0x900100200400700600500a00800000b003, 0x100400300800700600200b00000900500a, 0x200000900800700300100600b00a004005, 0x500a00900800200b000001007006003004, 0xb00a009002000004003007001005006008, 0xb00a000003004001009002005008007006])
def distances : Fin 12 → Fin 12 → ℕ := lookupCell (Array.mk [0x2005008006004001007009003000000000, 0x3001008006004002005007000000000000, 0x2004007003006008005001000000000000, 0x3005007002008001004000000000006000, 0x7005001003006004000000000008002000, 0x7005008001003000000000006004002000, 0x3005002007000000000006008001004000, 0x6008002000000000004007001003005000, 0x3001000000000005008006004002007000, 0x2000000000005003001008006004007000, 0x8001003006002005007004000, 0x1004007009002006003005008000])
def root : Fin 12 → Fin 12 := ![2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ pathCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, pathCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : pathCoRotation 12 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 12) : Fin 35 :=
  ⟨lookupCell (Array.mk [0x1008007006005004003002001000000000, 0x1101000f00e00d00c00b00a009000000000, 0x18017016015014013012000000000000004, 0x1d01c00901b01a001019000000000010005, 0x2102000200a01f01e00000000001800f000, 0x1901202200300b00000000001c01400e007, 0x100c01301e00000000002001b004011001, 0xd01f01a00000000001402100501600b008, 0x1500600000000001b00e01e01d01700a003, 0x2200000000001600100700f01a013009002, 0x1700802001c01f01001200c006, 0x101d02101102201801901500d001]) i j % 35,by omega⟩
def faceWalkTable : Fin 12 → Fin 12 → ℕ := lookupCell (Array.mk [0x3000000000000000000000000000000000, 0x0, 0x1000000000002, 0x1000000001000000000000002002, 0x1001000000000000000002002002, 0x1001000001001000000000002002002002, 0x6001001001000000000002002001002002, 0x1001001000000000001002001002002002, 0x1001000000000001001002002002002002, 0x1000000000001005001001002002002002, 0x1001001001002001002002002, 0x4001001001002001002002002007])
def faceRepTable : Fin 35 → Fin 12 × Fin 12 := ![(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (3,5), (3,7), (3,8), (3,10), (3,11), (4,6), (4,7), (4,10), (4,11), (5,9)]
def faceCode (d : pathCoArc 12) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : pathCoArc 12) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 35) : pathCoArc 12 :=
  ⟨faceRepTable i, (show ∀ a, pathCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 12 × Fin 12) : Fin 12 × Fin 12 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : pathCoArc 12) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : pathCoArc 12) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : pathCoArc 12 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 35 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, pathCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, pathCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem arcCount : Nat.card (pathCoArc 12) = 110 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem realizes : pathCoRealizes 12 5 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold pathCoFaces
  rw [faceCount,path_no_isolated (by omega),path_connected (by omega),arcCount]
  norm_num

theorem minimum : pathCoMinimum 12 5 := by
  refine ⟨realizes,?_⟩
  rintro j ⟨s, hs, eq⟩
  rw [arcCount, path_connected (by omega)] at eq
  have bound := path_face_count_bound (by omega) hs (path_rotation_moves (by omega) hs)
  rw [arcCount] at bound
  omega

end Path12

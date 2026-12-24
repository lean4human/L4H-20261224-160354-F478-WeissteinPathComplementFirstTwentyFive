import PathPacked




namespace Path10

open Equiv Function

def table : Fin 10 → Fin 10 → Fin 10 := packedTable (Array.mk [0x2006003004008009005007001000, 0x6004009005003007008002001000, 0x6005000004007008003002001009, 0x5001009008006004003002000007, 0x2001007005004003009008006, 0x7000002006005004009008003001, 0x4003007006005000001009002008, 0x1008007006009003000005004002, 0x9008007000002001006004003005, 0x9008005002003001006000007004])
def inverse : Fin 10 → Fin 10 → Fin 10 := packedTable (Array.mk [0x4005002008003006007009001000, 0x7003004009006008005002001000, 0x4005009008006003002001007, 0x7006000005009004003002008001, 0x2001006000005004003008007009, 0x3002009006005004001007000008, 0x2000007006005009008001003004, 0x5008007006002001004000009003, 0x9008007003000002001005004006, 0x9008001003007000005006004002])
def distances : Fin 10 → Fin 10 → ℕ := lookupCell (Array.mk [0x5002006004007003001000000, 0x2006001003004000005000000000, 0x1004006002005003000000000000, 0x5001004000006000000000002003, 0x3001006005000000000002000004, 0x1004002000000000000003006005, 0x3006000000000004000002001005, 0x6002003005001004, 0x2004006001005000003, 0x6001007004000002005003])
def root : Fin 10 → Fin 10 := ![9, 4, 0, 6, 1, 3, 3, 9, 1, 3]

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ pathCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, pathCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : pathCoRotation 10 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 10) : Fin 22 :=
  ⟨lookupCell (Array.mk [0x7006005004003002001000000000, 0xd00c00b00a009008003000000000, 0x1101000f00e00a000000000005, 0x1401300100901200000000000c003, 0xa00801400200000000001100b007, 0x1200e015000000000009010003006, 0xf00400000000001401300a009002, 0x1500000000001000b01400500d001, 0x1300601100c00e008004, 0xd01401500701200f00a000]) i j % 22,by omega⟩
def faceWalkTable : Fin 10 → Fin 10 → ℕ := lookupCell (Array.mk [0x0, 0x2000000000, 0x1000000000000002000000000002, 0x1002000000000000002003, 0x3001003001000000000002002002, 0x1001000000000000001002001002, 0x1001000000000002002001003002, 0x1000000000001001004001002002, 0x1001001001002002002, 0x1001002001002002004002])
def faceRepTable : Fin 22 → Fin 10 × Fin 10 := ![(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (2,5), (2,6), (2,7), (2,8), (3,5), (3,8), (3,9), (5,7)]
def faceCode (d : pathCoArc 10) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : pathCoArc 10) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 22) : pathCoArc 10 :=
  ⟨faceRepTable i, (show ∀ a, pathCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 10 × Fin 10) : Fin 10 × Fin 10 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : pathCoArc 10) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : pathCoArc 10) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : pathCoArc 10 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 22 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, pathCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, pathCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem arcCount : Nat.card (pathCoArc 10) = 72 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem realizes : pathCoRealizes 10 3 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold pathCoFaces
  rw [faceCount,path_no_isolated (by omega),path_connected (by omega),arcCount]
  norm_num

end Path10

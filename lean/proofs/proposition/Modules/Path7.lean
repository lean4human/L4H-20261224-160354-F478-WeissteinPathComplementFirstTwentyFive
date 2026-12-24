import PathPacked




namespace Path7

open Equiv Function

def table : Fin 7 → Fin 7 → Fin 7 := packedTable (Array.mk [0x3002006005004001000, 0x4003005006002001000, 0x4006000003002001005, 0x5001004003002000006, 0x5004003001006002, 0x6005004002000003001, 0x6005001000003002004])
def inverse : Fin 7 → Fin 7 → Fin 7 := packedTable (Array.mk [0x4003002006005001000, 0x3004006005002001000, 0x5000006003002001004, 0x6004003002005001, 0x1005004003000002006, 0x6005004001003000002, 0x6005000002001004003])
def distances : Fin 7 → Fin 7 → ℕ := lookupCell (Array.mk [0x4001003000002000000, 0x1003002000000000000, 0x1000002000000000003, 0x1000000000002003, 0x2000000000000001003, 0x1002000003, 0x4002001000003])
def root : Fin 7 → Fin 7 := ![3, 3, 5, 6, 2, 1, 1]

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ pathCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, pathCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : pathCoRotation 7 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 7) : Fin 8 :=
  ⟨lookupCell (Array.mk [0x4003002001000000000, 0x6006005003000000000, 0x7000006000000000002, 0x1007000000000006003, 0x5000000000002006004, 0x6007003000, 0x4007006005001]) i j % 8,by omega⟩
def faceWalkTable : Fin 7 → Fin 7 → ℕ := lookupCell (Array.mk [0x0, 0x3000000002000000000, 0x1005000000000002, 0x1002000000000002003, 0x1000000000001006002, 0x1003001002, 0x1001004002002])
def faceRepTable : Fin 8 → Fin 7 × Fin 7 := ![(0,2), (0,3), (0,4), (0,5), (0,6), (1,4), (1,5), (2,6)]
def faceCode (d : pathCoArc 7) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : pathCoArc 7) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 8) : pathCoArc 7 :=
  ⟨faceRepTable i, (show ∀ a, pathCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 7 × Fin 7) : Fin 7 × Fin 7 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : pathCoArc 7) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : pathCoArc 7) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : pathCoArc 7 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 8 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, pathCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, pathCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem arcCount : Nat.card (pathCoArc 7) = 30 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem realizes : pathCoRealizes 7 1 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold pathCoFaces
  rw [faceCount,path_no_isolated (by omega),path_connected (by omega),arcCount]
  norm_num

end Path7

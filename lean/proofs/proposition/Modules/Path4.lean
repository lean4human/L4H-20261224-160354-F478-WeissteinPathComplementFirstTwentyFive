import PathPacked
import PathSmall




namespace Path4

open Equiv Function

def table : Fin 4 → Fin 4 → Fin 4 := packedTable (Array.mk [0x2003001000, 0x3002001000, 0x3002001000, 0x3002000001])
def inverse : Fin 4 → Fin 4 → Fin 4 := packedTable (Array.mk [0x2003001000, 0x3002001000, 0x3002001000, 0x3002000001])
def distances : Fin 4 → Fin 4 → ℕ := lookupCell (Array.mk [0x1000000000, 0x0, 0x0, 0x1000])
def root : Fin 4 → Fin 4 := ![2, 3, 0, 0]

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ pathCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, pathCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : pathCoRotation 4 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 4) : Fin 1 :=
  ⟨lookupCell (Array.mk [0x0, 0x0, 0x0, 0x0]) i j % 1,by omega⟩
def faceWalkTable : Fin 4 → Fin 4 → ℕ := lookupCell (Array.mk [0x2000000000, 0x4000000000, 0x1, 0x3005])
def faceRepTable : Fin 1 → Fin 4 × Fin 4 := ![(0,2)]
def faceCode (d : pathCoArc 4) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : pathCoArc 4) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 1) : pathCoArc 4 :=
  ⟨faceRepTable i, (show ∀ a, pathCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : pathCoArc 4) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : pathCoArc 4) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : pathCoArc 4 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 1 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, pathCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, pathCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem arcCount : Nat.card (pathCoArc 4) = 6 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem realizes : pathCoRealizes 4 0 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold pathCoFaces
  rw [faceCount,path_isolated_four, path_components_four,arcCount]
  norm_num

theorem minimum : pathCoMinimum 4 0 := ⟨realizes, fun _ _ => Nat.zero_le _⟩

end Path4

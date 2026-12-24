import PathPacked
import PathSmall




namespace Path3

open Equiv Function

def table : Fin 3 → Fin 3 → Fin 3 := packedTable (Array.mk [0x2001000, 0x2001000, 0x2001000])
def inverse : Fin 3 → Fin 3 → Fin 3 := packedTable (Array.mk [0x2001000, 0x2001000, 0x2001000])
def distances : Fin 3 → Fin 3 → ℕ := lookupCell (Array.mk [0x0, 0x0, 0x0])
def root : Fin 3 → Fin 3 := ![2, 1, 0]

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ pathCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, pathCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : pathCoRotation 3 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 3) : Fin 1 :=
  ⟨lookupCell (Array.mk [0x0, 0x0, 0x0]) i j % 1,by omega⟩
def faceWalkTable : Fin 3 → Fin 3 → ℕ := lookupCell (Array.mk [0x0, 0x0, 0x1])
def faceRepTable : Fin 1 → Fin 3 × Fin 3 := ![(0,2)]
def faceCode (d : pathCoArc 3) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : pathCoArc 3) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 1) : pathCoArc 3 :=
  ⟨faceRepTable i, (show ∀ a, pathCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : pathCoArc 3) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : pathCoArc 3) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : pathCoArc 3 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 1 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, pathCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, pathCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem arcCount : Nat.card (pathCoArc 3) = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem realizes : pathCoRealizes 3 0 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold pathCoFaces
  rw [faceCount,path_isolated_three, path_components_three,arcCount]
  norm_num

theorem minimum : pathCoMinimum 3 0 := ⟨realizes, fun _ _ => Nat.zero_le _⟩

end Path3

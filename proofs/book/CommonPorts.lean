import CriticalLists

/-! # A single colouring tests the ports of all replacements -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {Q : Finset V}

/-- A possible obstruction attached to a coloured set H. The candidate
x has all its exterior neighbours in M. A port p shares an interior
neighbour with x. Each port may be certified by a different graph. -/
def LowFan (G : SimpleGraph V) (H M : Finset V) (p : V) : Prop :=
  p ∈ H ∧ ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj) (S D : Finset V) (x z : V),
    (∀ ⦃u v⦄, F.Adj u v → G.Adj u v) ∧ ¬ ColOn F S 4 ∧
    D ⊆ lowPart F 4 S ∧ ConnOn F D ∧
    S \ D ⊆ insert x H ∧ x ∉ H ∧ x ∈ S \ D ∧ p ∈ S \ D ∧
    (∀ v ∈ H, F.Adj x v → v ∈ M) ∧ z ∈ D ∧ F.Adj z x ∧ F.Adj z p

variable {H M : Finset V} {p : V} {c : V → ℕ}

/-- Try the port's colour at the candidate. A repeated colour at
the common neighbour is enough to extend over the connected lows. -/
theorem LowFan.forced (h : LowFan G H M p) (paint : FourOn G H c) :
    c p ∈ M.image c := by
  obtain ⟨ph,F,dec,S,D,x,z,sub,bad,low,conn,ext,out,xs,ps,near,zd,zx,zp⟩ := h
  by_contra no
  let f := Function.update c x (c p)
  have atX : f x = c p := Function.update_self ..
  have same (u) (k : u ∈ H) : f u = c u :=
    Function.update_of_ne (show u ≠ x from fun e => out (e ▸ k)) _ _
  have edge (u) (k : u ∈ H) (e : F.Adj x u) : f x ≠ f u := by
    rw [atX,same u k]
    exact fun a => no (mem_image.mpr ⟨u,near u k e,a.symm⟩)
  have good : FourOn F (S \ D) f := by
    constructor
    · intro u k
      rcases mem_insert.mp (ext k) with rfl|l
      · rw [atX]; exact paint.bound _ ph
      rw [same u l]; exact paint.bound _ l
    intro u k v l e
    rcases mem_insert.mp (ext k) with rfl|uh
    · exact edge _ ((mem_insert.mp (ext l)).resolve_left e.ne.symm) e
    rcases mem_insert.mp (ext l) with rfl|vh
    · exact (edge _ uh e.symm).symm
    rw [same u uh,same v vh]
    exact paint.valid u uh v vh (sub e)
  apply bad
  apply good.extend_repeats low
  intro v k
  refine ⟨z,zd,?_,conn v k z zd⟩
  intro inj
  have eq := inj (show x ∈ anchors F (S \ D) z from mem_anchors.mpr ⟨xs,zx⟩)
    (show p ∈ anchors F (S \ D) z from mem_anchors.mpr ⟨ps,zp⟩) (atX.trans (same p ph).symm)
  exact out (eq.symm ▸ ph)

/-- The ports together are colourable with at most |M| colours.
In particular, two stationary neighbours force a bipartite graph. -/
theorem port_colours (paint : FourOn G H c)
    (all : ∀ p ∈ Q, LowFan G H M p) : ColOn G Q M.card := by
  let L := M.image c
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥L = L.card by simp)
  let f := fun x => if h : c x ∈ L then (e ⟨c x,h⟩).val else 0
  refine ⟨f,?_,?_⟩
  · intro x k
    have h : c x ∈ L := (all x k).forced paint
    dsimp [f]
    rw [dite_eq_left h]
    exact (e ⟨c x,h⟩).isLt.trans_le card_image_le
  intro x k y l adj eq
  have u : c x ∈ L := (all x k).forced paint
  have v : c y ∈ L := (all y l).forced paint
  dsimp [f] at eq
  rw [dite_eq_left u,dite_eq_left v] at eq
  exact paint.valid x (all x k).1 y (all y l).1 adj
    (congrArg Subtype.val (e.injective (Fin.ext eq)))

/-- A clique of ports cannot be larger than the common set M.
The candidates and their private pieces need not be disjoint. -/
theorem port_clique (paint : FourOn G H c)
    (all : ∀ p ∈ Q, LowFan G H M p) (cl : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v) : Q.card ≤ M.card := by
  have inj : Set.InjOn c (↑Q : Set V) := fun u h v k eq =>
    by_contra fun ne => paint.valid u (all u h).1 v (all v k).1 (cl u h v k ne) eq
  rw [← card_image_of_injOn inj]
  exact (card_le_card (image_subset_iff.mpr (fun p h => (all p h).forced paint))).trans card_image_le

#print axioms port_colours
#print axioms port_clique
end ThreeEdges.Support.Policy

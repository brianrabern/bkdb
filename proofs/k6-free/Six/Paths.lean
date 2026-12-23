import Six.Frame

/-! # Components of the bipartite side and rotation of their representatives -/
open Finset Relation
open BK9.K6Free (degIn_insert_of_notMem)
namespace BK9.Six
open GallaiForest
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J R C D P A B T U : Finset V} {x y p q t : V}

omit [DecidableRel G.Adj] in
theorem crit_connected_delete (h : Crit G 2 C) (hx : x ∈ C) : ConnOn G (C.erase x) := by
  classical
  intro u hu v hv
  by_contra no
  let Z := Reach G (C.erase x) u
  obtain ⟨c,hc,cc⟩ := h.2 v (mem_erase.mp hv).2
  obtain ⟨e,he,ee⟩ := h.2 u (mem_erase.mp hu).2
  have cx := hc x (mem_erase.mpr ⟨(mem_erase.mp hv).1.symm,hx⟩)
  let f := Equiv.swap (e x) (c x)
  have good : ∀ z ∈ C.erase u, f (e z) < 2 := by
    intro z hz
    have i := he z hz
    have j := he x (mem_erase.mpr ⟨(mem_erase.mp hu).1.symm,hx⟩)
    unfold f
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  let k := fun i => if Z i then c i else f (e i)
  have one : ∀ i ∈ C, Z i ∨ i = x → i ∈ C.erase v ∧ k i = c i := by
    intro i hi b
    refine ⟨mem_erase.mpr ⟨?_,hi⟩,?_⟩
    · rintro rfl
      exact b.elim no (mem_erase.mp hv).1
    unfold k
    split
    · rfl
    next n =>
      rw [b.resolve_left n]
      exact Equiv.swap_apply_left _ _
  have other : ∀ i ∈ C, ¬ Z i → i ∈ C.erase u ∧ k i = f (e i) := by
    intro i hi b
    exact ⟨mem_erase.mpr ⟨by rintro rfl; exact b .refl,hi⟩,by simp [k,b]⟩
  refine h.1 ⟨k,fun i hi => ?_,fun i hi j hj ij => ?_⟩
  · by_cases a : Z i
    · obtain ⟨m,r⟩ := one i hi (.inl a)
      rw [r]; exact hc i m
    obtain ⟨m,r⟩ := other i hi a
    rw [r]; exact good i m
  have step : ∀ i, Z i → ∀ j ∈ C, G.Adj i j → Z j ∨ j = x := by
    intro a ha b hb ab
    by_cases n : b = x
    · exact .inr n
    exact .inl (ha.tail ⟨ab,mem_erase.mpr ⟨n,hb⟩⟩)
  by_cases z : Z i ∨ Z j
  · have m : Z i ∨ i = x := z.elim Or.inl fun b => step j b i hi ij.symm
    have n : Z j ∨ j = x := z.elim (fun b => step i b j hj ij) Or.inl
    rw [(one i hi m).2,(one j hj n).2]
    exact cc i (one i hi m).1 j (one j hj n).1 ij
  push Not at z
  rw [(other i hi z.1).2,(other j hj z.2).2]
  exact f.injective.ne (ee i (other i hi z.1).1 j (other j hj z.2).1 ij)

structure Piece (G : SimpleGraph V) (R T : Finset V) : Prop where
  sub : T ⊆ R
  conn : ConnOn G T
  closed : ∀ i ∈ T, ∀ j ∈ R, G.Adj i j → j ∈ T

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Piece.eq (a : Piece G R T) (b : Piece G R U) (i : x ∈ T) (j : x ∈ U) : T = U := by
  have sub : ∀ {B D : Finset V}, Piece G R B → Piece G R D → x ∈ B → x ∈ D → B ⊆ D := by
    intro B D h k xb xd v hv
    have r : Reach G B x v := h.conn _ xb _ hv
    clear hv
    induction r with
    | refl => exact xd
    | tail _ e ih => exact k.closed _ ih _ (h.sub e.2) e.1
  exact Subset.antisymm (sub a b i j) (sub b a j i)

variable [Fintype V]

structure Active (G : SimpleGraph V) [DecidableRel G.Adj] (J R : Finset V)
    (x : V) (T : Finset V) : Prop where
  opt : Opt G J R
  high : High G J x
  piece : Piece G R T
  ring : Ring G J R x (insert x T)

namespace Active
variable (a : Active G J R x T)
include a

theorem out : x ∉ R := disjoint_left.mp a.opt.1.1 a.high.1

theorem notT : x ∉ T := fun i => a.out (a.piece.sub i)

theorem large : 4 ≤ T.card := by
  have l := a.ring.large
  rw [card_insert_of_notMem a.notT] at l
  omega

theorem sat : ∀ i ∈ T, G.degree i = 6 := fun i hi => a.ring.sat i (mem_insert_of_mem hi)

theorem sees (i : p ∈ R) (e : G.Adj x p) : p ∈ T :=
  (mem_insert.mp (a.ring.closed x a.ring.root p (mem_insert_of_mem i) e)).resolve_left e.ne.symm

theorem step (i : p ∈ T) : Position G (J.erase x) (insert x R) p :=
  a.ring.move _ (mem_insert_of_mem i)

theorem across (hp : p ∈ T) (free : G.CliqueFree 3) (d : ∀ v, G.degree v ≤ 6)
    (hy : High G J y) (n : x ≠ y) : ¬ G.Adj y p := by
  intro b
  have i := a.piece.sub hp
  have o := a.opt
  have neigh := (exchange_data d o hy i b).2.1
  have u := a.ring.odd.2.2.2 p (mem_insert_of_mem hp)
  rw [degIn_insert_of_notMem a.notT] at u
  have l := degIn_mono (G := G) a.piece.sub p
  have e : G.Adj p x := by split at u <;> first | assumption | omega
  have m : ¬ G.Adj x y := by
    exact no_common free b.symm e.symm
  exact avoid d o a.high hy n m a.ring (mem_insert_of_mem hp) b.symm

theorem touches (d : ∀ v, G.degree v ≤ 6) : ∃ i ∈ T, G.Adj x i := by
  obtain ⟨i,m,e⟩ := degIn_pos_iff.mp
    (show 0 < degIn G R x by rw [two d a.opt a.high]; decide)
  exact ⟨i,a.sees m e,e⟩

theorem private_path (d : ∀ v, G.degree v ≤ 6) (free : G.CliqueFree 3)
    (b : Active G J R y U) (n : x ≠ y) : Disjoint T U := by
  refine disjoint_left.mpr fun i hi hj => ?_
  have eq := a.piece.eq b.piece hi hj
  obtain ⟨z,hz,e⟩ := b.touches d
  exact a.across (eq.symm ▸ hz) free d b.high n e

theorem endpoint_iff (hp : p ∈ T) : G.Adj p x ↔ degIn G T p = 1 := by
  have eq := a.ring.odd.2.2.2 p (mem_insert_of_mem hp)
  rw [degIn_insert_of_notMem a.notT] at eq
  split at eq <;> simp_all only [true_iff,false_iff] <;> omega

end Active

def enter (J : Finset V) (x p : V) := insert p (J.erase x)
def turn (R : Finset V) (x p : V) := (insert x R).erase p

variable (d : ∀ v, G.degree v ≤ 6) (free : G.CliqueFree 3)
include d free

theorem activity (o : Opt G J R) (hx : High G J x) : ∃ T, Active G J R x T := by
  obtain ⟨C,c⟩ := ring d free o hx
  refine ⟨C.erase x,o,hx,⟨?_,crit_connected_delete c.crit c.root,?_⟩,by rw [insert_erase c.root]; exact c⟩
  · intro i hi
    exact (mem_insert.mp (c.sub (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
  intro i hi j hj e
  exact mem_erase.mpr ⟨fun k => disjoint_left.mp o.1.1 hx.1 (k ▸ hj),
    c.closed i (mem_erase.mp hi).2 j (mem_insert_of_mem hj) e⟩

theorem Active.rotate (a : Active G J R x T) (hp : p ∈ T) :
    Active G (enter J x p) (turn R x p) p (turn T x p) := by
  have k := a.step hp
  obtain ⟨U,u⟩ := activity d free k.opt k.high
  have eq : insert p U = insert x T := by
    have sub : insert p U ⊆ insert x T := by
      intro i hi
      have r : Reach G (insert p U) p i := u.ring.crit.connOn _ u.ring.root i hi
      clear hi
      induction r with
      | refl => exact mem_insert_of_mem hp
      | @tail i j _ e ih =>
        apply a.ring.closed i ih j _ e.1
        rcases mem_insert.mp (u.ring.sub e.2) with rfl|l
        · exact mem_insert_of_mem (a.piece.sub hp)
        exact (mem_erase.mp l).2
    refine eq_of_subset_of_card_le sub ?_
    by_contra! lt
    obtain ⟨v,hv,n⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    exact u.ring.crit.1 ((a.ring.crit.2 v hv).mono fun _ h =>
      mem_erase.mpr ⟨fun m => n (m ▸ h),sub h⟩)
  have r : turn T x p = U := by unfold turn; rw [← eq,erase_insert u.notT]
  rw [r]
  exact u

omit d free [DecidableRel G.Adj] [Fintype V] in
theorem Piece.transfer (a : Piece G R T) (i : p ∉ T)
    (n : ∀ z ∈ T, ¬ G.Adj x z) : Piece G (turn R x p) T := by
  refine ⟨fun z hz => mem_erase.mpr ⟨fun e => i (e ▸ hz),mem_insert_of_mem (a.sub hz)⟩,a.conn,?_⟩
  intro j hj k hk e
  rcases mem_insert.mp (mem_erase.mp hk).2 with rfl|m
  · exact (n j hj e.symm).elim
  exact a.closed j hj k m e

omit d free in
theorem Active.stays (a : Active G J R x T) (b : Piece G R U)
    (dis : Disjoint T U) (hp : p ∈ T) : Piece G (turn R x p) U :=
  b.transfer (disjoint_left.mp dis hp) fun _ hz e =>
    disjoint_left.mp dis (a.sees (b.sub hz) e) hz

omit d free in
theorem Active.back (a : Active G J R x T) (hp : p ∈ T)
    (b : Piece G (turn R x p) U) (dis : Disjoint (turn T x p) U) : Piece G R U := by
  have px : p ≠ x := fun e => a.notT (e ▸ hp)
  have out : x ∉ U := disjoint_left.mp dis (mem_erase.mpr ⟨px.symm,mem_insert_self _ _⟩)
  have sub : U ⊆ R := fun _ i => (mem_insert.mp (mem_erase.mp (b.sub i)).2).resolve_left
    (fun e => out (e ▸ i))
  refine ⟨sub,b.conn,?_⟩
  intro i hi j hj e
  by_cases m : j = p
  · subst j
    have k := a.piece.closed p hp i (sub hi) e.symm
    exact (disjoint_left.mp dis (mem_erase.mpr ⟨e.ne,mem_insert_of_mem k⟩) hi).elim
  exact b.closed i hi j (mem_erase.mpr ⟨m,mem_insert_of_mem hj⟩) e

end BK9.Six

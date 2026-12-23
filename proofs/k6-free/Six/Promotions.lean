import Six.Paths

/-! # Promotion through any position and the cost of shared paths -/
open Finset
open BK9.K6Free (degIn_insert_of_notMem)
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J R T U D E : Finset V} {x y p q t u : V}

def fresh (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (x p : V) :=
  anchors G (highs G (enter J x p)) p

def Ends (G : SimpleGraph V) (D : Finset V) (x : V) :=
  ∃ r ∈ D, ∃ s ∈ D, r ≠ s ∧ G.Adj x r ∧ G.Adj x s

variable (d : ∀ v, G.degree v ≤ 6) (f : G.CliqueFree 3)
include d f

omit f in
theorem Active.ends (a : Active G J R x T) : Ends G T x := by
  obtain ⟨r,i,s,j,n⟩ := one_lt_card.mp
    (show 1 < (anchors G R x).card from (show 1 < degIn G R x by rw [two d a.opt a.high]; decide))
  obtain ⟨m,e⟩ := mem_anchors.mp i
  obtain ⟨l,b⟩ := mem_anchors.mp j
  exact ⟨r,a.sees m e,s,a.sees l b,n,e,b⟩

omit d f in
theorem new_degree (a : Active G J R x T) (hp : p ∈ T) {t : V} :
    degIn G (enter J x p) t + (if G.Adj t x then 1 else 0) =
    degIn G J t + (if G.Adj t p then 1 else 0) := by
  have l := degIn_insert_of_notMem (G := G) (x := t) (notMem_erase x J)
  rw [insert_erase a.high.1] at l
  rw [enter,degIn_insert_of_notMem (a.step hp).out]
  omega

/-- No rival of degree at least three sees two vertices of a high's path
when the rival misses that high. -/
theorem no_rival (a : Active G J R x T) (tj : t ∈ J) (ge : 3 ≤ degIn G J t)
    (n : t ≠ x) (miss : ¬ G.Adj t x) (e : Ends G T t) : False := by
  obtain ⟨r,i,s,j,k,b,c⟩ := e
  have z := a.rotate d f i
  have l := new_degree (t := t) a i
  simp only [miss,b,↓reduceIte] at l
  have tm : t ∈ enter J x r := mem_insert_of_mem (mem_erase.mpr ⟨n,tj⟩)
  have bound := max_four d z.opt tm
  have h : High G (enter J x r) t := ⟨tm,by omega⟩
  exact z.across (mem_erase.mpr ⟨k.symm,mem_insert_of_mem j⟩) f d h b.ne.symm c

theorem new_high (a : Active G J R x T) (hp : p ∈ T) (ht : t ∈ fresh G J x p) :
    t ∈ J ∧ t ≠ x ∧ ¬ G.Adj t x ∧ degIn G J t = 3 := by
  obtain ⟨m,e⟩ := mem_anchors.mp ht
  have k := mem_highs.mp m
  obtain ⟨n,tj⟩ := mem_erase.mp ((mem_insert.mp k.1).resolve_left e.ne.symm)
  have miss : ¬ G.Adj t x := by
    intro b
    have r := a.rotate d f hp
    exact r.across (show x ∈ turn T x p from mem_erase.mpr
      ⟨fun h => a.notT (h.symm ▸ hp),mem_insert_self _ _⟩) f d k e.ne b
  have l := new_degree (t := t) a hp
  simp only [miss,e.symm,↓reduceIte,k.2] at l
  exact ⟨tj,n,miss,by omega⟩

theorem many (best : Best G J R) (a : Active G J R x T) (hp : p ∈ T) :
    degIn G (highs G J) x ≤ (fresh G J x p).card := by
  let K := insert x (anchors G (highs G J) x)
  have sub : K ⊆ highs G J := by
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact mem_highs.mpr a.high
    exact (mem_anchors.mp h).1
  have r := a.rotate d f hp
  have inc : highs G (enter J x p) ⊆ insert p (fresh G J x p ∪ (highs G J \ K)) := by
    intro i hi
    by_cases n : i = p
    · exact mem_insert.mpr (.inl n)
    apply mem_insert_of_mem
    by_cases b : G.Adj p i
    · exact mem_union_left _ (mem_anchors.mpr ⟨hi,b⟩)
    have h := mem_highs.mp hi
    obtain ⟨ix,j⟩ := mem_erase.mp ((mem_insert.mp h.1).resolve_left n)
    have miss := r.across (show x ∈ turn T x p from mem_erase.mpr
      ⟨fun e => a.notT (e.symm ▸ hp),mem_insert_self _ _⟩) f d h (Ne.symm n)
    have l := new_degree (t := i) a hp
    have u : ¬ G.Adj i p := fun e => b e.symm
    simp only [u,miss,↓reduceIte,h.2] at l
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_highs.mpr ⟨j,by omega⟩,
      fun z => miss (mem_anchors.mp ((mem_insert.mp z).resolve_left ix)).2.symm⟩)
  have b := best.2 _ _ r.opt
  have l := (card_le_card inc).trans (card_insert_le _ _)
  have k := card_union_le (fresh G J x p) (highs G J \ K)
  have m := card_sdiff_of_subset sub
  have q := card_le_card sub
  have c : K.card = (anchors G (highs G J) x).card + 1 :=
    card_insert_of_notMem (fun h => (mem_anchors.mp h).2.ne rfl)
  unfold degIn
  omega

/-- A promotion records the source high, the chosen replacement, and the
path used by the newly high vertex. -/
structure Promotion (G : SimpleGraph V) [DecidableRel G.Adj] (J R : Finset V)
    (x : V) (T : Finset V) (p t : V) (D : Finset V) : Prop where
  src : Active G J R x T
  pos : p ∈ T
  new : t ∈ fresh G J x p
  dst : Active G (enter J x p) (turn R x p) t D

namespace Promotion
variable (h : Promotion G J R x T p t D)
include h

omit d f in
theorem adj : G.Adj t p := (mem_anchors.mp h.new).2.symm

theorem profile : t ∈ J ∧ t ≠ x ∧ ¬ G.Adj t x ∧ degIn G J t = 3 :=
  new_high d f h.src h.pos h.new

theorem back : Piece G R D := h.src.back h.pos h.dst.piece
  ((h.src.rotate d f h.pos).private_path d f h.dst h.adj.ne.symm)

theorem split : Disjoint T D := by
  refine disjoint_left.mpr fun i hi hj => ?_
  have ne := (mem_erase.mp (h.dst.piece.sub hj)).1
  exact disjoint_left.mp ((h.src.rotate d f h.pos).private_path d f h.dst h.adj.ne.symm)
    (mem_erase.mpr ⟨ne,mem_insert_of_mem hi⟩) hj

/-- The destination was inactive. -/
theorem unused (b : Active G J R y U) : Disjoint U D := by
  refine disjoint_left.mpr fun i hi hj => ?_
  have eq := b.piece.eq (h.back d f) hi hj
  subst U
  have n : y ≠ x := by
    rintro rfl
    obtain ⟨r,i,e⟩ := b.touches d
    exact disjoint_left.mp (h.split d f) (h.src.sees (b.piece.sub i) e) i
  have j := new_degree (t := y) h.src h.pos
  have ge : 3 ≤ degIn G (enter J x p) y := by
    rw [b.high.2] at j
    split at j <;> omega
  obtain ⟨r,m,e⟩ := b.touches d
  have a : G.Adj r t := (h.dst.endpoint_iff m).mpr ((b.endpoint_iff m).mp e.symm)
  have ne : y ≠ t := by
    intro z
    have l := (h.profile d f).2.2.2
    rw [← z,b.high.2] at l
    omega
  exact no_rival d f h.dst (mem_insert_of_mem (mem_erase.mpr ⟨n,b.high.1⟩))
    ge ne (no_common f a e) (b.ends d)

theorem unique (b : Promotion G J R y U q t E) : x = y ∧ p = q ∧ D = E := by
  have pq : p = q := by
    by_contra n
    have m : q ∈ turn R x p := mem_erase.mpr ⟨(Ne.symm n),mem_insert_of_mem (b.src.piece.sub b.pos)⟩
    exact disjoint_left.mp (h.unused d f b.src) b.pos (h.dst.sees m b.adj)
  have xy : x = y := by
    by_contra n
    exact disjoint_left.mp (h.src.private_path d f b.src n) h.pos (pq.symm ▸ b.pos)
  subst y q
  obtain ⟨r,i,e⟩ := h.dst.touches d
  exact ⟨rfl,rfl,h.dst.piece.eq b.dst.piece i (b.dst.sees (h.dst.piece.sub i) e)⟩

theorem shared (b : Promotion G J R y U q u D) (n : t ≠ u) : G.Adj u x := by
  have pq : p ≠ q := by
    intro eq
    have xy : x = y := by
      by_contra ne
      exact disjoint_left.mp (h.src.private_path d f b.src ne) h.pos (eq.symm ▸ b.pos)
    subst y q
    obtain ⟨r,i,_⟩ := h.dst.touches d
    exact disjoint_left.mp (h.dst.private_path d f b.dst n) i i
  have up : ¬ G.Adj u p := by
    intro e
    have m : p ∈ turn R y q := mem_erase.mpr ⟨pq,mem_insert_of_mem (h.src.piece.sub h.pos)⟩
    exact disjoint_left.mp (h.split d f) h.pos (b.dst.sees m e)
  obtain ⟨uj,_,_,ud⟩ := b.profile d f
  have ux : u ≠ x := by
    intro eq
    rw [eq,h.src.high.2] at ud
    omega
  by_contra miss
  have l := new_degree (t := u) h.src h.pos
  simp only [miss,up,↓reduceIte,ud] at l
  obtain ⟨r,i,e⟩ := b.dst.touches d
  have a : G.Adj r t := (h.dst.endpoint_iff i).mpr ((b.dst.endpoint_iff i).mp e.symm)
  exact no_rival d f h.dst (mem_insert_of_mem (mem_erase.mpr ⟨ux,uj⟩))
    (by omega) n.symm (no_common f a e) (b.dst.ends d)

end Promotion
end BK9.Six

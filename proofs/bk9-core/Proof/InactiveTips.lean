import InactiveOmitted

/-! XII §3. Original witness data at a labelled tip of a nonlarge three.
The counted contacts and the opposite fours here are on the other side of
the partition, prior to any identification. -/
namespace BK9.V3.Inactive
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
variable {S U X Q : Finset V} {P : Finset (Finset V)} {T : V → Finset V} {q a b v u : V}
variable {D : Finset V} {Y : V → V} [DecidableRel H.Adj]

variable {L : Finset V} {x t z : V} {B : Finset V → Finset V} {C : V → Finset V}

structure Tip (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (U : Finset V) (T : V → Finset V)
    (B : Finset V → Finset V) (C : V → Finset V) (Q : Finset V) (x t : V) (L : Finset V) : Prop where
  member : t ∈ Q
  low : t ∈ lowPart G 4 S
  mates : L ⊆ S
  size : L.card = 3
  off : x ∉ L
  edges : ∀ z ∈ L, G.Adj t z
  labels : ∀ q ∈ U, ¬Disjoint (insert t L) (four T q) → insert t L = four T q
  small : ∀ R ∈ P, R.card = 4 → Disjoint L R
  missing : ∀ z ∈ L, ∀ a ∈ L, ∀ b ∈ L, z ≠ a → z ≠ b → a ≠ b → G.Adj z a ∨ G.Adj z b
  counted : C t ⊆ B Q
  isolated : ∀ R ∈ P, R ≠ Q → Disjoint (B Q) (B R)
  protected_high : ∀ z ∈ L, z ∈ active G S U →
    (∀ u ∈ L, u ≠ z → u ∈ lowPart G 4 S) ∧ (∀ u ∈ L, u ≠ z → G.Adj z u) ∧
    ((group P z).card = 1 ∨ ((group P z).card = 2 ∧ ∃ w ∈ B (group P z), w ∈ C t))

/-- For a three with a missing edge, either the edge was omitted in a large
class or each active high has the labelled tip furnished by V and VIII. -/
def Threes (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (U : Finset V) (T : V → Finset V)
    (B : Finset V → Finset V) (C : V → Finset V) : Prop :=
  ∀ Q ∈ P, Q.card = 3 → ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ¬G.Adj a b →
    (a ∉ labels U T ∧ b ∉ labels U T ∧ incoming G S P U a = 0 ∧ incoming G S P U b = 0) ∨
    (∀ x ∈ Q, x ∈ active G S U → ∃ t L, Tip G S P U T B C Q x t L)

theorem Tip.whole_mate (p : Tip G S P U T B C Q x t L) :
    ∃ z ∈ L, ∀ u ∈ L, z ≠ u → G.Adj z u := by
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp p.size
  have ha : a ∈ L := by simp [eq]
  have hb : b ∈ L := by simp [eq]
  have hc : c ∈ L := by simp [eq]
  have ma := p.missing a ha b hb c hc ab ac bc
  have mb := p.missing b hb a ha c hc ab.symm bc ac
  have mc := p.missing c hc a ha b hb ac.symm bc.symm ab
  have all (u v w : V) (hu : u ∈ L) (cov : ∀ z ∈ L, z = u ∨ z = v ∨ z = w)
      (e : G.Adj u v) (f : G.Adj u w) : ∃ z ∈ L, ∀ i ∈ L, z ≠ i → G.Adj z i := by
    refine ⟨u,hu,?_⟩
    intro i hi ne
    rcases (cov _ hi).resolve_left (Ne.symm ne) with rfl | rfl <;> assumption
  by_cases e : G.Adj a b
  · rcases mc with h | h
    · exact all a b c ha (by simp [eq]) e h.symm
    exact all b a c hb (by simp [eq]) e.symm h.symm
  exact all c a b hc (by simp [eq]) (ma.resolve_left e).symm
    (mb.resolve_left (fun k => e k.symm)).symm

structure Labelled (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (U : Finset V) (T : V → Finset V) (Y : V → V)
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (B : Finset V → Finset V) (C : V → Finset V) (Q : Finset V) (x t : V) (L : Finset V) :
    Prop extends Final G S P U T Y H X where
  row : Tip G S P U T B C Q x t L
  group_mem : Q ∈ retained P H X
  three_group : Q.card = 3
  xq : x ∈ Q
  survives : x ∈ highs H X

namespace Labelled
variable (p : Labelled G S P U T Y H X B C Q x t L)
include p

theorem tx : t ∈ X := p.position p.group_mem p.row.member
theorem out : t ∉ L := fun h => (p.row.edges _ h).ne rfl
theorem free (hz : z ∈ L) : z ∉ labels U T := by
  intro k
  obtain ⟨q,hq,f⟩ := mem_biUnion.mp k
  have eq := p.row.labels q hq (fun d => disjoint_left.mp d (mem_insert_of_mem hz) f)
  exact p.avoids p.tx (mem_biUnion.mpr ⟨q,hq,eq ▸ mem_insert_self ..⟩)
theorem saved : L ⊆ X := fun _ h => by
  rw [p.shore]
  exact mem_sdiff.mpr ⟨p.row.mates h,p.free h⟩
theorem low_survives (hz : z ∈ X) (lo : z ∈ lowPart G 4 S) : z ∈ lowPart H 4 X :=
  mem_filter.mpr ⟨hz,by rw [p.degree _ hz,(mem_filter.mp lo).2,ite_self]⟩
theorem tip_low : t ∈ lowPart H 4 X := p.low_survives p.tx p.row.low
theorem neighbour (hz : z ∈ L) : H.Adj t z :=
  p.old _ p.tx _ (p.saved hz) (p.row.edges _ hz)
theorem unmarked_high (hz : z ∈ L) (hi : z ∈ highs G S) : z ∈ highs H X ∧
    (group (retained P H X) z).card = 1 ∧ (∀ u ∈ L, u ≠ z → u ∈ lowPart H 4 X) := by
  have act : z ∈ active G S U := mem_sdiff.mpr ⟨hi,fun k =>
    p.free hz (mem_biUnion.mpr ⟨z,k,mem_insert_self ..⟩)⟩
  obtain ⟨lows,edges,alt⟩ := p.row.protected_high _ hz act
  obtain ⟨r,zr⟩ := p.own act
  have one : (group P z).card = 1 := by
    rcases alt with h | ⟨two,w,hw,hit⟩
    · exact h
    have ne : group P z ≠ Q := by intro e; rw [e,p.three_group] at two; contradiction
    exact (disjoint_left.mp (p.row.isolated _ r ne) (p.row.counted hit) hw).elim
  have no : z ∉ U.image Y := by
    intro k
    obtain ⟨q,hq,rfl⟩ := mem_image.mp k
    have sub : insert t L ⊆ S := insert_subset (mem_filter.mp p.row.low).1 p.row.mates
    have dis : Disjoint (insert t L) (T q) := by
      apply Finset.disjoint_left.mpr
      intro u hu h
      have lab : u ∈ labels U T := mem_biUnion.mpr ⟨q,hq,mem_insert_of_mem h⟩
      rcases mem_insert.mp hu with rfl | m
      · exact p.avoids p.tx lab
      exact p.free m lab
    have le := p.no_three hq sub dis
    have d : ((insert t L).erase (Y q)).card ≤ degIn G (insert t L) (Y q) := by
      apply le_degIn_of_subset (erase_subset ..)
      intro u hu
      obtain ⟨ne,i⟩ := mem_erase.mp hu
      rcases mem_insert.mp i with rfl | m
      · exact (p.row.edges _ hz).symm
      exact edges _ m ne
    rw [card_erase_of_mem (mem_insert_of_mem hz),card_insert_of_notMem p.out,p.row.size] at d
    omega
  have zh := p.live_iff.mpr ⟨act,no⟩
  have h : group P z ∈ retained P H X := mem_filter.mpr ⟨r,z,mem_inter.mpr ⟨zr,zh⟩⟩
  exact ⟨zh,by rw [p.core.group_eq h zr,one],fun u hu ne => p.low_survives (p.saved hu) (lows u hu ne)⟩

end Labelled
end BK9.V3.Inactive

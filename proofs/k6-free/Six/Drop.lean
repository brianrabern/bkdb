import Six.Joint

/-! # The critical subsets at the first drop below degree three -/
open Finset
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J R A B I L S T U C : Finset V} {x p u v : V}

variable (d : ∀ v, G.degree v ≤ 6) (f : G.CliqueFree 3)
include d f

/-- Record the critical subset just before departure. Every choice
missing p (including both endpoints) deletes the same vertices from all
critical subsets. -/
def DropAt (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (p : V)
    (I L S : Finset V) : Prop :=
  ∃ x T, S ⊆ I ∧ Crit G 3 S ∧ High G S x ∧ Active G I L x T ∧ G.Adj p x ∧
    p ∈ lows G S ∧ (∀ u ∉ C, Ends G C u → G.Adj p u → u ∈ lows G S) ∧
    ∀ q ∈ T, ¬ G.Adj p q → ∀ D ⊆ enter I x q, Crit G 3 D →
      p ∉ D ∧ ∀ u ∉ C, Ends G C u → G.Adj p u → u ∉ D

def Drop (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (p : V) : Prop :=
  ∃ I L S, DropAt G C p I L S

/-- Common local argument for the first and last drop. -/
theorem Active.fall (a : Active G J R p U) (piece : Piece G L U) (pi : p ∈ I)
    (s : S ⊆ I) (c : Crit G 3 S) (h : High G S x) (b : Active G I L x T)
    (n : ¬ Touch G U x) (e : G.Adj p x) (three : degIn G I p = 3) :
    DropAt G (insert p U) p I L S := by
    have ne : x ≠ p := e.ne.symm
    have dis := b.away d ⟨piece.sub,piece.closed⟩ n
    have keep := fun z (i : z ∈ T) => b.stays piece dis i
    have stay : ∀ z, p ∈ enter I x z := fun _ => mem_insert_of_mem (mem_erase.mpr ⟨ne.symm,pi⟩)
    have ps := critical_neighbour d b.opt s h pi e.symm
    have lo := c.le_degIn ps
    have up := degIn_mono (G := G) s p
    have eq : anchors G S p = anchors G I p := eq_of_subset_of_card_le
      (filter_subset_filter _ s) (show degIn G I p ≤ degIn G S p by omega)
    refine ⟨x,T,s,c,h,b,e,low_mem.mpr ⟨ps,by omega⟩,?_,?_⟩
    · intro u out m g
      have ui : u ∈ I := by
        obtain ⟨i,j,r⟩ := m.touch
        have all : u ∈ I ∪ L := b.opt.1.2.1.symm ▸ mem_univ _
        exact (mem_union.mp all).resolve_right fun z =>
          out (mem_insert_of_mem (piece.closed i j u z r.symm))
      have k : u ∈ anchors G I p := mem_anchors.mpr ⟨ui,g⟩
      rw [← eq] at k
      have us := (mem_anchors.mp k).1
      have lt : degIn G I u ≠ 4 := fun t => a.protect d f b.opt piece m.touch g ⟨ui,t⟩
      have := max_four d b.opt ui
      have := c.le_degIn us
      have := degIn_mono (G := G) s u
      exact low_mem.mpr ⟨us,by omega⟩
    intro z hz miss D sub crit
    have w := new_degree (t := p) b hz
    simp only [e,miss,↓reduceIte] at w
    have k := a.exclude d f (b.rotate d f hz).opt (keep z hz) (stay z) (by omega) sub crit
    exact ⟨k.1,fun u _ m g => k.2 u g m.touch⟩

/-- Preserve the prefix and suffix of the run on either side of the
critical subset just before the first loss below degree three. -/
theorem Run.locate (r : Run G U I L A B) (a : Active G J R p U)
    (piece : Piece G L U) (pi : p ∈ I) (ge : 3 ≤ degIn G I p) (low : degIn G A p ≤ 2) :
    ∃ M N D, Run G U I L M N ∧ Run G U M N A B ∧ Piece G N U ∧
      DropAt G (insert p U) p M N D := by
  induction r with
  | stop => omega
  | @step I L A B S T x q s c h b n pos rest ih =>
    have ne : x ≠ p := by
      obtain ⟨i,j,g⟩ := a.touches d
      exact fun z => n ⟨i,j,z ▸ g⟩
    have dis := b.away d (show Fixed G L U from ⟨piece.sub,piece.closed⟩) n
    have keep := fun z (i : z ∈ T) => b.stays piece dis i
    have stay : ∀ z, p ∈ enter I x z := fun _ => mem_insert_of_mem (mem_erase.mpr ⟨ne.symm,pi⟩)
    by_cases next : 3 ≤ degIn G (enter I x q) p
    · obtain ⟨M,N,D,pre,post,fixed,w⟩ := ih (keep q pos) (stay q) next low
      exact ⟨M,N,D,.step s c h b n pos pre,post,fixed,w⟩
    have l := new_degree (t := p) b pos
    have e : G.Adj p x := by by_contra miss; simp only [miss,↓reduceIte] at l; omega
    have three : degIn G I p = 3 := by simp only [e,↓reduceIte] at l; omega
    exact ⟨I,L,S,.stop,.step s c h b n pos rest,piece,a.fall d f piece pi s c h b n e three⟩

theorem Run.drop (r : Run G U I L A B) (a : Active G J R p U)
    (piece : Piece G L U) (pi : p ∈ I) (ge : 3 ≤ degIn G I p) (low : degIn G A p ≤ 2) :
    Drop G (insert p U) p := by
  obtain ⟨M,N,D,_,_,_,w⟩ := r.locate d f a piece pi ge low
  exact ⟨M,N,D,w⟩

/-- All positions have a drop, possibly in different critical subsets.
At internal positions the two neighbours' twins are among the lows. -/
theorem Terminal.drop (k : Terminal G J R F) (a : Active G J R x T)
    (n : ¬ Touch G F x) (hp : p ∈ T) (s : S ⊆ J) (c : Crit G 3 S) (h : High G S x) :
    Drop G (insert x T) p := by
  obtain ⟨A,B,run,_,t,b,_,ne⟩ := k.alternate d f a n hp s c h
  have z := a.rotate d f hp
  have r := (run.relax subset_union_right).drop d f z z.piece z.high.1
    (by rw [z.high.2]; decide) (b.other d f z ne.symm).2.2
  rwa [turn,insert_erase (mem_insert_of_mem hp)] at r

end BK9.Six

import AgreementPeers

/-! The high clique on the single side of a mixed leaf. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

variable {U T : Finset V}

theorem Duo.forceEnd (p : Duo G S T D U) (cl : Clustered G (S \ T))
    (a : Request G (S \ T) D x y) (b : Request G (S \ T) D z y)
    (e : G.Adj x z) (r : Request G (S \ T) U u v) (path : Reach G (S \ T) u y) :
    u = y ∧ Reach G (S \ T) v x ∧ v ≠ x ∧ v ≠ z := by
  have vx := (p.side a r.flip).resolve_right
    (fun vy => r.sep (path.trans (Reach.symm vy r.r)))
  have vz := vx.tail ⟨e,b.l⟩
  have l := p.shared a.flip r path vx cl
  have d := p.shared b.flip r path vz cl
  rcases l with ⟨k,m⟩|⟨k,m⟩
  · exact ⟨k,vx,m,(d.resolve_right (fun t => t.1 k)).2⟩
  exact (e.ne (m.symm.trans (d.resolve_left (fun t => k t.1)).2)).elim

theorem Least.twoMates (h : Least G S) (p : Piece G S (lowPart G 4 S) U)
    (m : u ∈ S \ lowPart G 4 S) (big : 3 ≤ degIn G U u) :
    ∃ v ∈ S \ lowPart G 4 S, ∃ w ∈ S \ lowPart G 4 S,
      v ≠ u ∧ w ≠ u ∧ ¬Reach G (S \ lowPart G 4 S) v w ∧
      (∃ i ∈ U, G.Adj i u ∧ G.Adj i v) ∧ (∃ j ∈ U, G.Adj j u ∧ G.Adj j w) := by
  have mu : u ∈ S \ U := sdiff_subset_sdiff Subset.rfl p.inside m
  obtain ⟨B,sub,sz,k,g⟩ := h.threeContacts p.inside p.cn mu big
  have f : Fan G S B u := ⟨sub.trans p.inside,sz,k,sdiff_subset_sdiff Subset.rfl sub mu,g⟩
  obtain ⟨v,l,w,r,ne,hv,hw⟩ := f.highPair h
  have high {j} (hj : HighAt G S j) : j ∈ S \ lowPart G 4 S :=
    mem_sdiff.mpr ⟨hj.1,fun n => by have := hj.2; have := (mem_filter.mp n).2; omega⟩
  obtain ⟨c,t,d⟩ := h.crit.colour_proper (sdiff_ssubset f.sub (card_pos.mp (by omega)))
  have sep : ¬Reach G (S \ lowPart G 4 S) v w := fun path =>
    d _ (Fan.mem l).1 _ (Fan.mem r).1 (h.clustered _ (high hv) _ (high hw) path ne)
      ((f.agree h l r ne).2.2.2 c ⟨t,d⟩)
  have contact {j} (n : j ∈ mates G S B u) : ∃ i ∈ U, G.Adj i u ∧ G.Adj i j := by
    obtain ⟨i,s,a⟩ := degIn_pos_iff.mp (Fan.mem n).2.2
    exact ⟨i,sub s,(g _ s).symm,a.symm⟩
  exact ⟨v,high hv,w,high hw,(Fan.mem l).2.1,(Fan.mem r).2.1,sep,contact l,contact r⟩

theorem Least.forkSide (h : Least G S) (p : Duo G S (lowPart G 4 S) D U)
    (a : Request G (S \ lowPart G 4 S) D x y) (b : Request G (S \ lowPart G 4 S) D z y)
    (e : G.Adj x z) (m : u ∈ S \ lowPart G 4 S) (path : Reach G (S \ lowPart G 4 S) u y)
    (big : 3 ≤ degIn G U u) : u = y ∧ 0 < degIn G (S \ lowPart G 4 S) y := by
  let W := S \ lowPart G 4 S
  obtain ⟨v,l,w,r,d,k,sep,left,right⟩ := h.twoMates p.second m big
  have force {j} (n : j ∈ W) (f : ∃ i ∈ U, G.Adj i u ∧ G.Adj i j) (s : ¬Reach G W u j) :
      u = y ∧ Reach G W j x :=
    (p.forceEnd h.clustered a b e ⟨m,n,s,f⟩ path).imp_right And.left
  have pos {j} (n : j ∈ W) (ne : j ≠ u) (s : Reach G W u j) : 0 < degIn G W u :=
    degIn_pos_iff.mpr ⟨j,n,h.clustered _ m _ n s ne.symm⟩
  by_cases t : Reach G W u v
  · have eq := (force r right (fun q => sep ((Reach.symm t m).trans q))).1
    exact ⟨eq,eq ▸ pos l d t⟩
  obtain ⟨eq,vx⟩ := force l left t
  have uw : Reach G W u w := by
    by_contra q
    exact sep (vx.trans (Reach.symm (force r right q).2 r))
  exact ⟨eq,eq ▸ pos r k uw⟩

end BK9.V3.Agreement

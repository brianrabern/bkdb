import AgreementForkSide

/-! A free contact into a two-connected component is universal as
soon as some color on its residual list is also free. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

variable {T : Finset V} {K : Finset ℕ} {k : ℕ}

omit [Fintype V] in
theorem Frozen.universal (p : Frozen G S T D c K) (cl : Clustered G (S \ T))
    (cn : TwoConnOn G D) (m : i ∈ D) (n : u ∈ anchors G (S \ T) i)
    (free : c u ∉ K) (l : k ∈ residual G S T c i) (spare : k ∉ K) :
    ∀ j ∈ D, G.Adj j u := by
  obtain ⟨a,e⟩ := mem_anchors.mp n
  obtain ⟨C,g⟩ := lists_equal cn ⟨i,m⟩ (fun _ r => p.piece.room c r) p.base
  let d j := if Reach G (S \ T) u j then Equiv.swap (c u) k (c j) else c j
  have bd := mem_range.mp (mem_sdiff.mp l).1
  have hd : FourOn G (S \ T) d := swapShore p.proper u (p.proper.bound _ a) bd
  have bad := p.stuck d hd (by
    intro j _ t r
    unfold d
    split
    · have fix : Equiv.swap (c u) k t = t :=
        Equiv.swap_apply_of_ne_of_ne (fun f => free (f ▸ r)) (fun f => spare (f ▸ r))
      exact ⟨fun f => (congrArg _ f).trans fix,
        fun f => (Equiv.swap (c u) k).injective (f.trans fix.symm)⟩
    exact Iff.rfl)
  obtain ⟨B,h⟩ := lists_equal cn ⟨i,m⟩ (fun _ r => p.piece.room d r) bad
  have hit : d u = k := by simp only [d,ite_eq_left (show Reach G (S \ T) u u from .refl),Equiv.swap_apply_left]
  have no : k ∉ residual G S T d i :=
    fun f => (mem_sdiff.mp f).2 (mem_image.mpr ⟨u,n,hit⟩)
  intro j r
  rw [(h _ m).1,← (h _ r).1] at no
  have prev : k ∈ residual G S T c j := by rw [(g _ r).1,← (g _ m).1]; exact l
  have got : k ∈ (anchors G (S \ T) j).image d :=
    Classical.byContradiction fun f => no (mem_sdiff.mpr ⟨mem_range.mpr bd,f⟩)
  obtain ⟨v,s,t⟩ := mem_image.mp got
  obtain ⟨mv,b⟩ := mem_anchors.mp s
  unfold d at t
  split at t
  next path =>
    have eq : u = v := by
      by_contra ne
      exact p.proper.valid _ a _ mv (cl _ a _ mv path ne)
        ((Equiv.swap (c u) k).injective ((Equiv.swap_apply_left ..).trans t.symm))
    exact eq.symm ▸ b
  exact ((mem_sdiff.mp prev).2 (mem_image.mpr ⟨v,s,t⟩)).elim

theorem Least.uniformCycle (h : Least G S) (m : D ∈ components G (lowPart G 4 S))
    (two : (components G (lowPart G 4 S)).card ≤ 2) (cn : TwoConnOn G D)
    (r : i ∈ D) (deg : degIn G D i = 2) :
    ∃ u ∈ S \ lowPart G 4 S, ∀ j ∈ D, G.Adj j u := by
  let T := lowPart G 4 S
  obtain ⟨c,K,f,_,sz⟩ := freeze h.crit m
  have small := Nat.le_of_lt_succ (sz.trans_le two)
  obtain ⟨C,g⟩ := lists_equal cn ⟨i,r⟩ (fun _ s => f.piece.room c s) f.base
  have count : degIn G T i = 2 := by
    rw [← deg]
    exact congrArg Finset.card (Subset.antisymm
      (show anchors G T i ⊆ anchors G D i from fun _ n =>
        mem_anchors.mpr ⟨f.piece.closed _ r _ (mem_anchors.mp n).1 (mem_anchors.mp n).2,
          (mem_anchors.mp n).2⟩)
      (fun _ n => mem_anchors.mpr ⟨f.piece.inside (mem_anchors.mp n).1,(mem_anchors.mp n).2⟩))
  have sum := degIn_union (G := G) (disjoint_sdiff (s := T) (t := S)) i
  rw [union_sdiff_of_subset f.piece.sub,count,(mem_filter.mp (f.piece.inside r)).2] at sum
  have many : K.card < #((anchors G (S \ T) i).image c) := by
    rw [card_image_iff.mpr (f.piece.inj f.base r)]
    change K.card < degIn G (S \ T) i
    omega
  obtain ⟨_,v,n⟩ := exists_mem_notMem_of_card_lt_card many
  obtain ⟨u,a,rfl⟩ := mem_image.mp v
  obtain ⟨k,l,o⟩ := exists_mem_notMem_of_card_lt_card
    (show K.card < #(residual G S T c i) by rw [(g _ r).1,← (g _ r).2,deg]; omega)
  exact ⟨u,(mem_anchors.mp a).1,f.universal h.clustered cn r a n l o⟩

end BK9.V3.Agreement

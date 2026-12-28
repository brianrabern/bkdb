import AgreementSwitch
import AgreementParity

/-! In a least counterexample the three contacts are the triangle itself. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T U : Finset V} {x y i : V}

theorem Least.noTurn (h : Least G S) (low : T ⊆ lowPart G 4 S) (cn : ConnOn G T)
    (sx : x ∈ S \ T) (sy : y ∈ S \ T) (xy : G.Adj x y)
    (dx : degIn G T x = 2) (dy : degIn G T y = 1)
    (fx : degIn G (S \ T) x ≤ 3) (fy : degIn G (S \ T) y ≤ 3)
    (mark : ∀ i ∈ T, ConnOn G (T.erase i) → G.Adj x i ∨ G.Adj y i)
    (turn : Turn G (S \ T) x y) : False := by
  by_cases two : TwoConnOn G T
  · obtain ⟨i,m,n⟩ := exists_mem_notMem_of_card_lt_card
      (show #(anchors G T y) < #(anchors G T x) from show degIn G T y < degIn G T x by omega)
    obtain ⟨l,e⟩ := mem_anchors.mp m
    exact turn.apart h.crit low sx sy two xy l e.symm (fun g => n (mem_anchors.mpr ⟨l,g.symm⟩))
      (by omega)
  have small : #(anchors G T x) + #(anchors G T y) ≤ 3 := by
    change degIn G T x + degIn G T y ≤ 3
    omega
  obtain ⟨i,m,c,d,b⟩ := markedEnd cn two (anchors G T y) small
    (fun i n k => (mark i n k).imp (fun e => mem_anchors.mpr ⟨n,e⟩)
      (fun e => mem_anchors.mpr ⟨n,e⟩))
  have other : ∃ j ∈ T, j ≠ i := exists_mem_ne (show 1 < T.card from
    lt_of_lt_of_le (show 1 < #(anchors G T x) from show 1 < degIn G T x by omega)
      (card_le_card (filter_subset ..))) i
  rcases mark i m c with l|r
  · exact turn.leaf h.crit low sx sy h cn xy m l.symm
      (fun g => b ⟨mem_anchors.mpr ⟨m,l⟩,mem_anchors.mpr ⟨m,g.symm⟩⟩) d fy other
  exact turn.rev.leaf h.crit low sy sx h cn xy.symm m r.symm
    (fun g => b ⟨mem_anchors.mpr ⟨m,g.symm⟩,mem_anchors.mpr ⟨m,r⟩⟩) d fx other

theorem Least.direct (h : Least G S) (low : T ⊆ lowPart G 4 S) (cn : ConnOn G T)
    (sx : x ∈ S \ T) (dx : degIn G T x = 3)
    (mark : ∀ i ∈ T, ConnOn G (T.erase i) → G.Adj x i) :
    T.card = 3 ∧ CliqueOn G T ∧ ∀ i ∈ T, G.Adj x i := by
  have cap := h.frame.cap x (mem_sdiff.mp sx).1
  by_cases two : TwoConnOn G T
  · have every := fun i n => mark i n (two.2 i n)
    have size : T.card = 3 := by
      have eq : anchors G T x = T := filter_eq_self.mpr every
      rw [← eq]; exact dx
    obtain ⟨D,s,k,l⟩ := contactTriangle h.crit.crit low cn sx cap dx.ge
    exact ⟨size,eq_of_subset_of_card_le s (size.trans k.symm).le ▸ l,every⟩
  obtain ⟨y,m,c,d,_⟩ := markedEnd cn two ∅
    (show #(anchors G T x) + (∅ : Finset V).card ≤ 3 by rw [card_empty,add_zero]; exact dx.le)
    (fun i n k => .inl (mem_anchors.mpr ⟨n,mark i n k⟩))
  have e := mark y m c
  have dt : degIn G (T.erase y) x = 2 := by
    have := degIn_erase_lt m e
    have := degIn_le_erase (G := G) T y x
    omega
  have dy : degIn G (T.erase y) y = 1 := by
    have le := (degIn_mono (G := G) (erase_subset y T) y).trans d
    have sz : 1 < T.card := lt_of_lt_of_le
      (show 1 < #(anchors G T x) from show 1 < degIn G T x by omega) (card_le_card (filter_subset ..))
    obtain ⟨i,n,b⟩ := exists_mem_ne sz y
    obtain ⟨u,k,v,l,o,g⟩ := exists_crossing cn (singleton_subset_iff.mpr m)
      (singleton_nonempty _) n (by simpa using b)
    have pos : 0 < degIn G (T.erase y) y := degIn_pos_iff.mpr
      ⟨v,mem_erase.mpr ⟨by simpa using o,l⟩,mem_singleton.mp k ▸ g⟩
    omega
  have sub := low.trans (filter_subset ..)
  have sum (D : Finset V) (s : D ⊆ S) (i : V) :
      degIn G D i + degIn G (S \ D) i = degIn G S i := by
    rw [← degIn_union disjoint_sdiff,union_sdiff_of_subset s]
  have r := sum T sub x
  have f := sum _ ((erase_subset y T).trans sub) x
  have g := sum _ ((erase_subset y T).trans sub) y
  have := (mem_filter.mp (low m)).2
  have turn := leafTurn h.crit low cn m d sx e (by omega)
  exfalso
  refine h.noTurn ((erase_subset y T).trans low) c
    (mem_sdiff.mpr ⟨(mem_sdiff.mp sx).1,fun n => (mem_sdiff.mp sx).2 (mem_erase.mp n).2⟩)
    (mem_sdiff.mpr ⟨sub m,notMem_erase y T⟩) e dt dy (by omega) (by omega) ?_ turn
  intro i n ci
  by_cases yi : G.Adj y i
  · exact .inr yi
  obtain ⟨v,l,b⟩ := degIn_pos_iff.mp (show 0 < degIn G (T.erase y) y by omega)
  have vi : v ≠ i := fun k => yi (k ▸ b)
  have co := connInsert ci (mem_erase.mpr ⟨vi,l⟩) b
  have eq : insert y ((T.erase y).erase i) = T.erase i := by
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨(mem_erase.mp n).1.symm,m⟩)]
  rw [eq] at co
  exact .inl (mark i (mem_erase.mp n).2 co)

/-- Any three contacts into a connected set of lows force a low triangle
all of whose vertices are adjacent to the specified outside vertex. -/
theorem Least.threeContacts (h : Least G S) (low : U ⊆ lowPart G 4 S)
    (cn : ConnOn G U) (sx : x ∈ S \ U) (dx : 3 ≤ degIn G U x) :
    ∃ T ⊆ U, T.card = 3 ∧ CliqueOn G T ∧ ∀ i ∈ T, G.Adj x i := by
  classical
  obtain ⟨A,s,c,d⟩ := connectedThree cn dx
  let F := U.powerset.filter fun T => ConnOn G T ∧ degIn G T x = 3
  obtain ⟨T,m,best⟩ := exists_min_image F Finset.card
    (show F.Nonempty from ⟨A,mem_filter.mpr ⟨mem_powerset.mpr s,c,d⟩⟩)
  obtain ⟨k,t,e⟩ := mem_filter.mp m
  have sub := mem_powerset.mp k
  refine ⟨T,sub,h.direct (sub.trans low) t (mem_sdiff.mpr
    ⟨(mem_sdiff.mp sx).1,fun l => (mem_sdiff.mp sx).2 (sub l)⟩) e ?_⟩
  intro i l w
  by_contra no
  have eq : anchors G (T.erase i) x = anchors G T x := by
    ext j
    simp only [mem_anchors,mem_erase]
    grind
  have le := best (T.erase i) (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset ..).trans sub),w,by rw [degIn,eq]; exact e⟩)
  exact (card_erase_lt_of_mem l).not_ge le

end BK9.V3.Agreement

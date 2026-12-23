import TwinPair

/-! # Deleting low twins and merging two of their contacts -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R Q : Finset V} {x y a b c : V}

abbrev mergePair (G : SimpleGraph V) (a b : V) :=
  contractClasses G {a,b} (fun _ => a)

theorem mergePair_bad (t : LowTwins G S x y) (crit : CriticalOn G S)
    (ha : a ∈ anchors G (S \ {x,y}) x) (hb : b ∈ anchors G (S \ {x,y}) x)
    (ab : a ≠ b) (miss : ¬ G.Adj a b) :
    ¬ ColOn (mergePair G a b) ({a} ∪ ((S \ {x,y}) \ {a,b})) 4 := by
  rintro ⟨c,bound,ok⟩
  let f (v : V) := if v ∈ ({a,b} : Finset V) then a else v
  have fs (v) (hv : v ∈ S \ {x,y}) : f v ∈ ({a} : Finset V) ∪ ((S \ {x,y}) \ {a,b}) := by
    unfold f
    split
    · simp
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hv,by assumption⟩)
  have h : FourOn G (S \ {x,y}) (c ∘ f) := by
    refine ⟨fun v hv => bound _ (fs _ hv), ?_⟩
    intro u hu v hv e
    apply ok _ (fs _ hu) _ (fs _ hv)
    by_cases i : u ∈ ({a,b} : Finset V) <;> by_cases j : v ∈ ({a,b} : Finset V) <;>
      simp only [f,i,j,↓reduceIte]
    · have := e.ne
      have := e.symm
      simp only [mem_insert,mem_singleton] at i j
      grind
    · exact .inr (.inr (.inl ⟨by simp,j,u,i,rfl,e⟩))
    · exact .inr (.inr (.inr ⟨by simp,i,v,j,rfl,e.symm⟩))
    · exact .inr (.inl ⟨i,j,e⟩)
  exact ab (crit.no_repetition t.pair_low (clique_two_conn t.pair_clique).1 h
    (mem_insert_self ..) ha hb (by simp [f]))

theorem LowTwins.merged_witness [Finite V] (t : LowTwins G S x y) (crit : CriticalOn G S)
    (ha : a ∈ anchors G (S \ {x,y}) x) (hb : b ∈ anchors G (S \ {x,y}) x)
    (ab : a ≠ b) (miss : ¬ G.Adj a b) :
    ∃ T ⊆ (S \ {x,y}) \ {a,b}, ∃ H ≤ mergePair G a b,
      CriticalOn H ({a} ∪ T) ∧ (({a} : Finset V) ∪ T).card < S.card := by
  classical
  obtain ⟨W,sub,H,le,cr,_⟩ := exists_criticalOn (mergePair_bad t crit ha hb ab miss)
  have small : S \ ({x,y} : Finset V) ⊂ S := sdiff_ssubset t.pair_sub ⟨x,by simp⟩
  have ww : W ⊆ S \ {x,y} := sub.trans
    (union_subset (singleton_subset_iff.mpr (mem_anchors.mp ha).1) sdiff_subset)
  have aw : a ∈ W := by
    by_contra no
    have out {v} (hv : v ∈ W) : v ∉ ({a,b} : Finset V) :=
      (mem_sdiff.mp ((mem_union.mp (sub hv)).resolve_left
        (fun h => no ((mem_singleton.mp h) ▸ hv)))).2
    apply cr.bad
    apply colOn_of_subgraph (crit.colour_proper small) ww
    exact fun _ hu _ hv e => (contractClasses_outside (out hu) (out hv)).mp (le e)
  have ts : W.erase a ⊆ (S \ {x,y}) \ {a,b} := by
    intro v hv
    obtain ⟨ne,k⟩ := mem_erase.mp hv
    exact (mem_union.mp (sub k)).resolve_left (fun h => ne (mem_singleton.mp h))
  refine ⟨W.erase a,ts,H,le,?_⟩
  rw [singleton_union,insert_erase aw]
  exact ⟨cr,lt_of_le_of_lt (card_le_card ww) (card_lt_card small)⟩

theorem pair_potential (G : SimpleGraph V) [DecidableRel G.Adj] (ab : a ≠ b) :
    potential G {a,b} = 18 - (if G.Adj a b then 4 else 0) := by
  have edge := @SimpleGraph.adj_comm V G b a
  simp only [potential,degIn,anchors,card_filter,sum_pair ab]
  split_ifs <;> first | omega | grind

theorem LowTwins.expand_pair (t : LowTwins G S x y) (rs : R ⊆ S \ {x,y})
    (ar : a ∈ R) (br : b ∈ R) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (eq : anchors G (S \ {x,y}) x = {a,b,c}) :
    potential G ({x,y} ∪ R) = potential G R - 2 - (if c ∈ R then 8 else 0) := by
  have cut : Disjoint ({x,y} : Finset V) R := disjoint_sdiff.mono_right rs
  have left (w) (hw : anchors G (S \ {x,y}) w = {a,b,c}) :
      degIn G R w = if c ∈ R then 3 else 2 := by
    have same : anchors G R w = R ∩ ({a,b,c} : Finset V) := by
      rw [← hw]
      ext v
      simp only [mem_anchors, mem_inter]
      exact ⟨fun h => ⟨h.1,rs h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [degIn,same]
    by_cases cr : c ∈ R
    · rw [ite_eq_left cr,inter_eq_right.mpr (insert_subset ar (insert_subset br
        (singleton_subset_iff.mpr cr))),card_insert_of_notMem (by simp [ab,ac]),card_pair bc]
    · have inter : R ∩ ({a,b,c} : Finset V) = {a,b} := by
        ext u
        simp only [mem_inter,mem_insert,mem_singleton]
        grind
      rw [ite_eq_right cr,inter,card_pair ab]
  rw [potential_union G cut,crossing_comm,crossing,sum_pair t.adj.ne,left _ eq,
    left _ (t.same.symm.trans eq),pair_potential G t.adj.ne, ite_eq_left t.adj]
  split_ifs <;> omega

theorem DensityMinimum.after_merge [Finite V] [DecidableRel (contractClasses G {a,b} (fun _ => a)).Adj] (m : DensityMinimum G S)
    (t : LowTwins G S x y) (sub : T ⊆ (S \ {x,y}) \ {a,b})
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (eq : anchors G (S \ {x,y}) x = {a,b,c}) (miss : ¬ G.Adj a b)
    (high : 5 ≤ degIn G S c) (le : H ≤ contractClasses G {a,b} (fun _ => a))
    (crit : CriticalOn H ({a} ∪ T)) (lt : (({a} : Finset V) ∪ T).card < S.card) :
    S \ {x,y} = {a,b} ∪ T ∧ FiveOreOn H ({a} ∪ T) ∧
      ContractOn G H {a,b} {a} T (fun _ => a) ∧
        crossing G {a,b} T = crossing (contractClasses G {a,b} (fun _ => a)) {a} T := by
  classical
  have ha : a ∈ anchors G (S \ {x,y}) x := by simp [eq]
  have hb : b ∈ anchors G (S \ {x,y}) x := by simp [eq]
  have hc : c ∈ anchors G (S \ {x,y}) x := by simp [eq]
  have rs : ({a,b} : Finset V) ∪ T ⊆ S \ {x,y} :=
    union_subset (insert_subset (mem_anchors.mp ha).1
      (singleton_subset_iff.mpr (mem_anchors.mp hb).1)) (sub.trans sdiff_subset)
  have cut : Disjoint ({a,b} : Finset V) T := disjoint_sdiff.mono_right sub
  have small : ({a} : Finset V) ⊆ {a,b} := singleton_subset_iff.mpr (by simp)
  have step := t.expand_pair rs (mem_union_left _ (by simp)) (mem_union_left _ (by simp))
    ab ac bc eq
  have drop := contractClasses_exact (G := G) (f := fun _ => a) small cut
  have one : potential (contractClasses G {a,b} (fun _ => a)) {a} = 9 := by
    simp [potential,degIn,anchors,filter_singleton]
  rw [pair_potential G ab,ite_eq_right miss,one] at drop
  have dh := potential_mono_edges (G := H) (H := contractClasses G {a,b} (fun _ => a)) ({a} ∪ T)
    (fun _ _ _ _ e => le e)
  have bound := m.smaller_order lt crit
  have top := bound.upper
  have less := contractClasses_crossing (G := G) (f := fun _ => a) small cut
  have size := crit.order_ge
  have large : 5 ≤ (({x,y} : Finset V) ∪ ({a,b} ∪ T)).card :=
    size.trans (card_le_card (union_subset
      (small.trans (subset_union_left.trans subset_union_right))
      (subset_union_right.trans subset_union_right)))
  have ws : ({x,y} : Finset V) ∪ ({a,b} ∪ T) ⊆ S :=
    union_subset t.pair_sub (rs.trans sdiff_subset)
  have cs := (t.both hc).1
  have c_in : c ∈ ({a,b} : Finset V) ∪ T := by
    by_contra no
    have out := (mem_anchors.mp hc).1
    have no' : c ∉ ({x,y} : Finset V) ∪ ({a,b} ∪ T) :=
      fun k => no ((mem_union.mp k).resolve_left (mem_sdiff.mp out).2)
    have sub' := (ssubset_iff_of_subset ws).mpr ⟨c,cs,no'⟩
    rw [ite_eq_right no] at step
    exact no' (m.all_highs sub' large (by omega) cs high)
  rw [ite_eq_left c_in] at step
  have covering : ({x,y} : Finset V) ∪ ({a,b} ∪ T) = S := by
    by_contra no
    have := m.ten (ssubset_of_subset_of_ne ws no) large
    omega
  rw [covering] at step
  have all : S \ {x,y} = {a,b} ∪ T := by
    rw [← covering,union_sdiff_cancel_left (disjoint_sdiff.mono_right rs)]
  have := m.large
  have ore : FiveOreOn H ({a} ∪ T) := bound.resolve_right (by omega)
  refine ⟨all,ore,⟨small,cut,?_⟩,by omega⟩
  intro u hu v hv
  refine ⟨fun h => le h,?_⟩
  intro e
  by_contra no
  have := potential_strict_edges (G := H) (H := contractClasses G {a,b} (fun _ => a))
    (fun _ _ _ _ edge => le edge) hu hv e no
  omega

/-- The expanded Ore core contains a four-clique whose only candidate high
vertex after the expansion is the third contact of the twins. -/
theorem DensityMinimum.no_twins [Finite V] (m : DensityMinimum G S) (t : LowTwins G S x y) :
    False := by
  classical
  obtain ⟨a,b,c,ab,ac,bc,eq,miss,high⟩ := t.order m
  obtain ⟨T,ts,H,le,crit,lt⟩ := t.merged_witness m.critical
    (show a ∈ _ by rw [eq]; simp) (show b ∈ _ by rw [eq]; simp) ab miss
  obtain ⟨all,ore,p,full⟩ := m.after_merge t ts ab ac bc eq miss high le crit lt
  have ss := sdiff_ssubset t.pair_sub (show ({x,y} : Finset V).Nonempty from ⟨x,by simp⟩)
  have tin := ts.trans sdiff_subset
  have te : TenOn H T := (m.ten_on ss).transfer tin (fun _ ha _ hb => (p.exterior ha hb).mp)
  have erase : (({a} : Finset V) ∪ T).erase a = T := by
    rw [← sdiff_singleton_eq_erase,union_sdiff_cancel_left (p.dis.mono_left p.sub)]
  obtain ⟨Q,qt,four,cl,low⟩ := ore.avoid_vertex (mem_union_left T (mem_singleton_self a))
    (by rw [erase]; exact te)
  rw [erase] at qt
  have qs : Q ⊆ S := qt.trans (tin.trans sdiff_subset)
  have cg : CliqueOn G Q := fun u hu v hv ne =>
    (p.exterior (qt hu) (qt hv)).mp (cl u hu v hv ne)
  have no : (Q.filter fun v => 5 ≤ degIn H ({a} ∪ T) v) = ∅ :=
    filter_eq_empty_iff.mpr fun v hv => by rw [low _ hv]; decide
  have before := p.highs qt
  rw [no,card_empty,full,← all] at before
  have only : (Q.filter fun v => 5 ≤ degIn G S v) ⊆ {c} := by
    intro v hv
    obtain ⟨vq,hv⟩ := mem_filter.mp hv
    apply mem_singleton.mpr
    by_contra vc
    have nx : ¬ G.Adj x v := by
      intro e
      have k : v ∈ anchors G (S \ {x,y}) x := mem_anchors.mpr ⟨tin (qt vq),e⟩
      have ne := (mem_sdiff.mp (ts (qt vq))).2
      rw [eq] at k
      simp only [mem_insert,mem_singleton] at k ne
      tauto
    have ny : ¬ G.Adj y v := by
      intro e
      have k := mem_anchors.mpr (show v ∈ S \ {x,y} ∧ G.Adj y v from ⟨tin (qt vq),e⟩)
      rw [← t.same] at k
      exact nx (mem_anchors.mp k).2
    have empty : degIn G {x,y} v = 0 := by
      have xv : ¬ G.Adj v x := fun e => nx e.symm
      have yv : ¬ G.Adj v y := fun e => ny e.symm
      simp [degIn,anchors,filter_insert,filter_singleton,xv,yv]
    have step := degIn_union (G := G) (disjoint_sdiff (s := ({x,y} : Finset V)) (t := S)) v
    rw [union_sdiff_of_subset t.pair_sub, empty] at step
    have pos := card_pos.mpr (show (Q.filter fun w => 5 ≤ degIn G (S \ {x,y}) w).Nonempty
      from ⟨v,mem_filter.mpr ⟨vq,by omega⟩⟩)
    omega
  have lt' := (m.two_highs qs cg four).trans (card_le_card only)
  simp at lt'

end BK9.V3

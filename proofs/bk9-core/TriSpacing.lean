import TriRoots

/-! A Brooks step with arbitrarily many exceptional vertices.
Only their separation matters, not their degrees. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

def NoDiamond (G : SimpleGraph V) (U : Finset V) :=
  ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∀ a ∈ U, G.Adj x a → G.Adj y a →
    ∀ b ∈ U, G.Adj x b → G.Adj y b → a = b

/-- Distinct members of E are at distance at least four in U. -/
structure Spaced (G : SimpleGraph V) (U E : Finset V) : Prop where
  far : ∀ a ∈ E, ∀ b ∈ E, ¬G.Adj a b
  same : ∀ x ∈ U, ∀ a ∈ E, ∀ b ∈ E, G.Adj x a → G.Adj x b → a = b
  next : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y →
    ∀ a ∈ E, ∀ b ∈ E, G.Adj x a → G.Adj y b → a = b

variable {E S D : Finset V}

omit [Fintype V] in
theorem noEnd (free : NoDiamond G U) (sep : Spaced G U E)
    (sub : D ⊆ U) (off : ∀ x ∈ D, x ∉ E)
    (bounds : ∀ x ∈ D, 2 ≤ degIn G D x ∧ degIn G D x ≤ 3 ∧
      (degIn G D x = 2 → ∃ y ∈ E, y ∈ U ∧ G.Adj x y))
    (ga : GallaiOn G D) (P : EndBlock G D B v) : False := by
  have chooseOther (x) (m : x ∈ B) (n : x ≠ v) (y : V) :
      ∃ z ∈ B, G.Adj x z ∧ z ≠ y := by
    have a := (bounds _ (P.subset m)).1
    rw [P.degIn_eq m n] at a
    obtain ⟨z,l,k⟩ := exists_mem_notMem_of_card_lt_card
      (show #({y} : Finset V) < #(anchors G B x) by rw [card_singleton]; exact a)
    exact ⟨_,(mem_anchors.mp l).1,(mem_anchors.mp l).2,fun e => k (mem_singleton.mpr e)⟩
  obtain ⟨x,m,n⟩ := exists_mem_notMem_of_card_lt_card
    (show #({v} : Finset V) < #B by rw [card_singleton]; exact P.two_le)
  have xv : x ≠ v := fun e => n (mem_singleton.mpr e)
  obtain ⟨y,l,e,yv⟩ := chooseOther _ m xv v
  have inU := P.subset.trans sub
  have two (z) (k : z ∈ B) (d : z ≠ v) : degIn G D z = 2 := by
    rw [P.degIn_eq k d]
    rcases P.clique_or_oddCycle ga with c|o
    · have le : #B ≤ 3 := by
        by_contra! large
        obtain ⟨b,h,r⟩ := exists_mem_notMem_of_card_lt_card
          (show #({x,y,v} : Finset V) < #B by
            rw [card_eq_three.mpr ⟨x,y,v,e.ne,xv,yv,rfl⟩]; omega)
        simp only [mem_insert,mem_singleton,not_or] at r
        exact r.2.2 (free _ (inU m) _ (inU l) e _ (inU h)
          (c _ m _ h (Ne.symm r.1)) (c _ l _ h (Ne.symm r.2.1)) _ (inU P.mem)
          (c _ m _ P.mem xv) (c _ l _ P.mem yv))
      have a := (bounds _ (P.subset k)).1
      rw [P.degIn_eq k d] at a
      have := c.degIn_add_one k
      omega
    exact o.2.2.2 z k
  obtain ⟨a,ma,ua,xa⟩ := (bounds _ (P.subset m)).2.2 (two _ m xv)
  have forced (s) (h : s ∈ B) (d : s ≠ v) (xs : G.Adj x s) : G.Adj s a := by
    obtain ⟨b,mb,_,sb⟩ := (bounds _ (P.subset h)).2.2 (two s h d)
    rwa [sep.next _ (inU m) _ (inU h) xs _ ma _ mb xa sb]
  have ya := forced y l yv e
  have last (p) (mp : p ∈ B) (q) (mq : q ∈ B) (d : p ≠ v) (pa : G.Adj p a)
      (qa : G.Adj q a) (pq : G.Adj p q) : G.Adj p v := by
    obtain ⟨z,h,pz,zq⟩ := chooseOther _ mp d q
    by_cases k : z = v
    · exact k ▸ pz
    obtain ⟨b,mb,_,zb⟩ := (bounds _ (P.subset h)).2.2 (two z h k)
    rw [← sep.next _ (inU mp) _ (inU h) pz _ ma _ mb pa zb] at zb
    exact (zq (free _ (inU mp) _ ua pa _ (inU h) pz zb.symm _ (inU mq) pq qa.symm)).elim
  have eq := free _ (inU m) _ (inU l) e _ ua xa ya _ (inU P.mem)
    (last x m y l xv xa ya e) (last y l x m yv ya xa e.symm)
  exact off v (P.subset P.mem) (eq ▸ ma)


/-- In a diamond-free graph, vertices above degree three may have
arbitrary degrees if they are pairwise at distance at least four. -/
theorem spacedBrooks (free : NoDiamond G U) (sep : Spaced G U E)
    (cap : ∀ x ∈ U, x ∉ E → degIn G U x ≤ 3) : ColOn G U 3 := by
  by_contra n
  let F := U.powerset.filter fun S => ¬ColOn G S 3
  obtain ⟨S,m,k⟩ := exists_min_image F Finset.card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),n⟩⟩
  obtain ⟨a,b⟩ := mem_filter.mp m
  have sub := mem_powerset.mp a
  have K : Crit G 3 S := by
    refine ⟨b,fun x l => by_contra fun t => ?_⟩
    exact (card_erase_lt_of_mem l).not_ge (k _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans sub),t⟩))
  have ex : (S \ E).Nonempty := by
    obtain ⟨x,l⟩ := K.nonempty
    by_cases d : x ∈ E
    · obtain ⟨y,h,e⟩ := degIn_pos_iff.mp ((by decide : 0 < 3).trans_le (K.le_degIn l))
      exact ⟨y,mem_sdiff.mpr ⟨h,fun t => sep.far _ d _ t e⟩⟩
    exact ⟨x,mem_sdiff.mpr ⟨l,d⟩⟩
  obtain ⟨x,l⟩ := ex
  let D := region G (S \ E) x
  have mx : x ∈ D := inRegion.mpr .refl
  have p : D ⊆ S \ E := regionSub l
  have off : ∀ y ∈ D, y ∉ E := fun _ h => (mem_sdiff.mp (p h)).2
  have s : D ⊆ S := p.trans sdiff_subset
  have eq (y) (h : y ∈ D) : degIn G S y = 3 :=
    le_antisymm ((degIn_mono sub y).trans (cap _ (sub (s h)) (off y h))) (K.le_degIn (s h))
  have ga := (lowGallai G 3 S K).mono (show D ⊆ lowPart G 3 S from
    fun y h => mem_filter.mpr ⟨s h,eq y h⟩)
  have bounds (y) (h : y ∈ D) : 2 ≤ degIn G D y ∧ degIn G D y ≤ 3 ∧
      (degIn G D y = 2 → ∃ z ∈ E, z ∈ U ∧ G.Adj y z) := by
    have one : degIn G (S ∩ E) y ≤ 1 := by
      apply card_le_one.mpr
      intro z mz w mw
      obtain ⟨r,e⟩ := mem_anchors.mp mz
      obtain ⟨t,d⟩ := mem_anchors.mp mw
      exact sep.same y (sub (s h)) z (mem_inter.mp r).2 w (mem_inter.mp t).2 e d
    have sum := degIn_union (G := G)
      (show Disjoint (S \ E) (S ∩ E) from Finset.disjoint_left.mpr
        fun _ i j => (mem_sdiff.mp i).2 (mem_inter.mp j).2) y
    rw [sdiff_union_inter,eq y h,← regionEq l h] at sum
    change 3 = degIn G D y + _ at sum
    refine ⟨by omega,by omega,fun e => ?_⟩
    obtain ⟨z,r,d⟩ := degIn_pos_iff.mp (show 0 < degIn G (S ∩ E) y by omega)
    exact ⟨z,(mem_inter.mp r).2,sub (mem_inter.mp r).1,d⟩
  by_cases t : TwoConnOn G D
  · have large := (bounds x mx).1.trans (card_le_card (show anchors G D x ⊆ D from filter_subset ..))
    exact noEnd free sep (s.trans sub) off bounds ga
      (show EndBlock G D D x from ⟨Subset.refl _,large,t,mx,fun _ _ _ _ a _ => a⟩)
  obtain ⟨_,_,_,_,P,_⟩ := exists_two_endBlocks (linked l) t
  exact noEnd free sep (s.trans sub) off bounds ga P

theorem sharedRoots (cap : Cap G) (X : Finset V)
    (hit : ∀ U ∈ pieces G, Tiled G U → ∃ x ∈ U, x ∈ X ∧ degIn G (highs G) x = 3)
    (free : NoDiamond G (highs G ∪ X)) (sep : Spaced G (highs G ∪ X) E)
    (bound : ∀ x ∈ highs G ∪ X, x ∉ E → degIn G (highs G ∪ X) x ≤ 3) :
    G.Colorable 4 :=
  rootColor cap X hit (spacedBrooks free sep bound)

end Reopen.Door.Clear.Tri.Signed

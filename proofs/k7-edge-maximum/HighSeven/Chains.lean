import HighSeven.Budget
import HighSeven.Six
import HighSeven.Rows
import HighSeven.InnerReduction

/-! ## Exchange.B.Orbit -/

section
namespace V5.B.Orbit

open BK9 BK9.K6Free BK9.Reverse Finset V5.B.Layers V5.B.Rings

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A B C D : Finset V} {x y z w : V}

structure State (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : Prop where
  two : ColOn G B 2
  six : (removable G Bᶜ 6).Nonempty

structure Largest (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : Prop
    extends State G B where
  best : ∀ A, State G A → A.card ≤ B.card

structure Sparse (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : Prop
    extends Largest G B where
  few : ∀ A, Largest G A → e2 G B ≤ e2 G A

def total (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :=
  ∑ v ∈ B, G.degree v

structure Ready (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : Prop
    extends Sparse G B where
  top : ∀ A, Sparse G A → total G A ≤ total G B

theorem start (m : Minimum G) : ∃ B, State G B := by
  have ne : (univ : Finset V).Nonempty := by
    by_contra n
    exact m.crit.1 (colOn_of_card_le (by rw [not_nonempty_iff_eq_empty.mp n]; simp))
  obtain ⟨x,hx⟩ := ne
  obtain ⟨B,A,e,d,b,a⟩ := colOn_split (a := 2) (r := 6) (m.crit.2 x hx)
  have out : x ∉ B := fun h => notMem_erase x univ
    (e ▸ mem_union_left A h)
  refine ⟨B,b,x,mem_removable.mpr ⟨mem_compl.mpr out,a.mono ?_⟩⟩
  intro i hi
  have k : i ∈ B ∪ A := e.symm ▸ mem_erase.mpr ⟨(mem_erase.mp hi).1,mem_univ _⟩
  exact (mem_union.mp k).resolve_left (mem_compl.mp (mem_erase.mp hi).2)

theorem exists_ready (m : Minimum G) : ∃ B, Ready G B := by
  classical
  have a : ∃ B, Largest G B := by
    obtain ⟨A,t⟩ := start m
    obtain ⟨B,hb,u⟩ := exists_max_image (univ.filter (State G)) card
      ⟨A,mem_filter.mpr ⟨mem_univ _,t⟩⟩
    exact ⟨B,(mem_filter.mp hb).2,fun _ i => u _ (mem_filter.mpr ⟨mem_univ _,i⟩)⟩
  have b : ∃ B, Sparse G B := by
    obtain ⟨A,t⟩ := a
    obtain ⟨B,hb,u⟩ := exists_min_image (univ.filter (Largest G)) (e2 G)
      ⟨A,mem_filter.mpr ⟨mem_univ _,t⟩⟩
    exact ⟨B,(mem_filter.mp hb).2,fun _ i => u _ (mem_filter.mpr ⟨mem_univ _,i⟩)⟩
  obtain ⟨A,t⟩ := b
  obtain ⟨B,hb,u⟩ := exists_max_image (univ.filter (Sparse G)) (total G)
    ⟨A,mem_filter.mpr ⟨mem_univ _,t⟩⟩
  exact ⟨B,(mem_filter.mp hb).2,fun _ i => u _ (mem_filter.mpr ⟨mem_univ _,i⟩)⟩

theorem State.bad (b : State G B) (m : Minimum G) : ¬ ColOn G Bᶜ 6 := by
  intro c
  exact m.crit.1 (by simpa using colOn_union_add b.two c)

theorem State.block (_b : State G B) (m : Minimum G) (h : x ∈ removable G Bᶜ 6) :
    ¬ ColOn G (insert x B) 2 := by
  intro c
  have e : insert x B ∪ Bᶜ.erase x = univ := by ext; simp; tauto
  apply m.crit.1
  rw [← e]
  exact colOn_union_add c (mem_removable.mp h).2

theorem degree (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (x : V) :
    degIn G B x + degIn G Bᶜ x = G.degree x := by
  rw [← degIn_union disjoint_compl_right,union_compl,degIn_univ]

theorem State.bound (b : State G B) (m : Minimum G) (h : x ∈ removable G Bᶜ 6) :
    2 ≤ degIn G B x ∧ degIn G Bᶜ x ≤ 7 := by
  have k := mem_compl.mp (mem_removable.mp h).1
  have le : 2 ≤ degIn G B x := by
    by_contra! l
    exact b.block m h (colOn_of_degIn_lt (by rw [erase_insert k]; exact b.two)
      (by rwa [degIn_insert_self]))
  have := degree G B x
  have := m.degree_le x
  omega

theorem State.full (b : State G B) (m : Minimum G) (h : x ∈ dense G Bᶜ) :
    x ∉ B ∧ G.degree x = 9 ∧ degIn G B x = 2 := by
  obtain ⟨r,k⟩ := mem_filter.mp h
  have := (b.bound m r).1
  have := degree G B x
  have := m.degree_le x
  exact ⟨mem_compl.mp (mem_removable.mp r).1,by omega,by omega⟩

theorem State.choice (b : State G B) (m : Minimum G) :
    (∃ Q ⊆ Bᶜ, G.IsNClique 7 Q) ∨ ∃ C, Cluster G (dense G Bᶜ) C 6 := by
  by_cases c : ∃ Q ⊆ Bᶜ, G.IsNClique 7 Q
  · exact .inl c
  exact .inr (Rings.six ⟨b.bad m,b.six,fun _ r => (b.bound m r).2,fun _ i k => c ⟨_,i,k⟩⟩)

theorem Largest.cap (b : Largest G B) (m : Minimum G) (h : x ∈ Bᶜ) :
    2 ≤ degIn G B x ∧ degIn G Bᶜ x ≤ 7 := by
  have xb := mem_compl.mp h
  obtain ⟨v,hv⟩ := b.six
  by_cases e : x = v
  · exact b.bound m (e ▸ hv)
  have le : 2 ≤ degIn G B x := by
    by_contra! l
    have c : ColOn G (insert x B) 2 :=
      colOn_of_degIn_lt (by rw [erase_insert xb]; exact b.two) (by rwa [degIn_insert_self])
    have s : State G (insert x B) := by
      obtain ⟨i,g⟩ := mem_removable.mp hv
      refine ⟨c,v,mem_removable.mpr ⟨mem_compl.mpr ?_,g.mono ?_⟩⟩
      · simp [Ne.symm e,mem_compl.mp i]
      intro w hw
      obtain ⟨t,r⟩ := mem_erase.mp hw
      exact mem_erase.mpr ⟨t,mem_compl.mpr (fun a => mem_compl.mp r (mem_insert_of_mem a))⟩
    have := b.best _ s
    rw [card_insert_of_notMem xb] at this
    omega
  have := degree G B x
  have := m.degree_le x
  omega

theorem Largest.trade (b : Largest G B) (h : x ∈ removable G Bᶜ 6)
    (w : y ∈ removable G (insert x B) 2) :
    Largest G ((insert x B).erase y) ∧ y ∈ removable G ((insert x B).erase y)ᶜ 6 := by
  obtain ⟨i,c⟩ := mem_removable.mp h
  obtain ⟨j,t⟩ := mem_removable.mp w
  have r : y ∈ removable G ((insert x B).erase y)ᶜ 6 := by
    refine mem_removable.mpr ⟨mem_compl.mpr (notMem_erase _ _),c.mono ?_⟩
    intro a ha
    simp only [mem_erase,mem_compl,mem_insert] at ha ⊢
    tauto
  exact ⟨⟨⟨t,y,r⟩,fun A u => by
    rw [card_erase_of_mem j,card_insert_of_notMem (mem_compl.mp i),Nat.add_sub_cancel]
    exact b.best _ u⟩,r⟩

theorem Sparse.limit (b : Sparse G B) (m : Minimum G) (h : x ∈ dense G Bᶜ)
    (w : y ∈ removable G (insert x B) 2) :
    degIn G (insert x B) y = 2 ∧ Sparse G ((insert x B).erase y) := by
  obtain ⟨xb,_,n⟩ := b.full m h
  have a := (b.trade (mem_filter.mp h).1 w).1
  have k := b.few _ a
  obtain ⟨j,t⟩ := mem_removable.mp w
  have p := e2_erase (G := G) j
  rw [e2_insert xb,n] at p
  have lo : 2 ≤ degIn G (insert x B) y :=
    le_of_not_gt (fun l => b.block m (mem_filter.mp h).1 (colOn_of_degIn_lt t l))
  exact ⟨by omega,a,fun A s => by have := b.few _ s; omega⟩

theorem Ready.move (b : Ready G B) (m : Minimum G) (h : x ∈ dense G Bᶜ)
    (w : y ∈ removable G (insert x B) 2) :
    G.degree y = 9 ∧ Ready G ((insert x B).erase y) ∧
    y ∈ dense G ((insert x B).erase y)ᶜ := by
  obtain ⟨xb,full,_⟩ := b.full m h
  obtain ⟨k,s⟩ := b.limit m h w
  have a := b.top _ s
  obtain ⟨j,_⟩ := mem_removable.mp w
  have t := add_sum_erase (insert x B) (fun i => G.degree i) j
  rw [sum_insert xb] at t
  have l := m.degree_le y
  unfold total at a
  have eq : G.degree y = 9 := by omega
  refine ⟨eq,⟨s,fun A g => ?_⟩,mem_filter.mpr ⟨(b.trade (mem_filter.mp h).1 w).2,?_⟩⟩
  · have := b.top _ g
    unfold total at *
    omega
  have u := degree G ((insert x B).erase y) y
  rw [degIn_erase_self,k] at u
  omega

structure Wheel (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (x : V)
    (C : Finset V) : Prop where
  sub : C ⊆ insert x B
  center : x ∈ C
  odd : OddCycleOn G C
  crit : Crit G 2 C
  closed : ∀ y ∈ C, ∀ z ∈ insert x B, G.Adj y z → z ∈ C
  swap : ∀ y ∈ C, G.degree y = 9 ∧ Ready G ((insert x B).erase y) ∧
    y ∈ dense G ((insert x B).erase y)ᶜ

theorem Ready.wheel (b : Ready G B) (m : Minimum G) (h : x ∈ dense G Bᶜ) :
    ∃ C, Wheel G B x C := by
  have bad := b.block m (mem_filter.mp h).1
  obtain ⟨C,s,c⟩ := exists_crit _ bad
  have xC : x ∈ C := by
    by_contra n
    exact c.1 (b.two.mono fun v i => (mem_insert.mp (s i)).resolve_left (fun e => n (e ▸ i)))
  have r v (u : v ∈ C) : v ∈ removable G (insert x B) 2 := by
    have p := c.connOn x xC v u
    induction p with
    | refl => exact mem_removable.mpr ⟨mem_insert_self ..,by rw [erase_insert (b.full m h).1]; exact b.two⟩
    | @tail v w pre edge ih =>
      have i : v ∈ C := by
        cases pre with
        | refl => exact xC
        | tail _ g => exact g.2
      exact low_propagates bad (ih i) (b.limit m h (ih i)).1.le (s edge.2) edge.1
  have d v (u : v ∈ C) : degIn G C v = 2 :=
    (degIn_mono s v).trans_eq (b.limit m h (r v u)).1 |>.antisymm (c.le_degIn u)
  have odd : OddCycleOn G C := by
    by_cases j : CliqueOn G C
    · have n := j.degIn_add_one xC
      rw [d _ xC] at n
      exact ⟨⟨1,by omega⟩,by omega,c.connOn,d⟩
    by_contra z
    obtain ⟨f,lt,pr⟩ := brooks_set c.connOn (S := range 2)
      (fun _ i => by rw [d _ i,card_range]) j z
    exact c.1 ⟨f,fun _ i => mem_range.mp (lt _ i),pr⟩
  refine ⟨C,s,xC,odd,c,?_,fun _ i => b.move m h (r _ i)⟩
  intro v hv w hw e
  have eq : anchors G C v = anchors G (insert x B) v :=
    eq_of_subset_of_card_le (filter_subset_filter _ s)
      (show degIn G (insert x B) v ≤ degIn G C v by rw [d _ hv,(b.limit m h (r _ hv)).1])
  exact (mem_anchors.mp (eq.symm ▸ (mem_anchors.mpr ⟨hw,e⟩ : w ∈ anchors G (insert x B) v) :
    w ∈ anchors G C v)).1

theorem Wheel.contains (p : Wheel G B x C) (_hx : x ∉ B)
    {v : V} (h : v ∈ C) (ne : v ≠ x) : v ∈ B :=
  (mem_insert.mp (p.sub h)).resolve_left ne

theorem Wheel.meet (p : Wheel G B x C) (q : Wheel G B y D) (hx : x ∉ B) (hy : y ∉ B)
    (ne : x ≠ y) (hit : ¬ Disjoint C D) : C.erase x ⊆ D := by
  have conn : ConnOn G (C.erase x) := by
    rw [← sdiff_singleton_eq_erase]
    exact Moon.crit_conn_off p.crit (by simp [CliqueOn])
  obtain ⟨u,i,j⟩ := not_disjoint_iff.mp hit
  have out : u ≠ x := by
    rintro rfl
    exact hx (q.contains hy j ne)
  intro v m
  have r := conn _ (mem_erase.mpr ⟨out,i⟩) _ m
  induction r with
  | refl => exact j
  | tail pre e ih =>
    have k := mem_erase.mp e.2
    exact q.closed _ (ih (BK9.GallaiForest.Reach.mem pre (mem_erase.mpr ⟨out,i⟩)))
      _ (mem_insert_of_mem (p.contains hx k.2 k.1)) e.1

theorem Wheel.joint (p : Wheel G B x C) (q : Wheel G B y D) (hx : x ∉ B) (hy : y ∉ B)
    (ne : x ≠ y) (hit : ¬ Disjoint C D) (h : w ∈ B) (a : G.Adj x w) : G.Adj y w := by
  have wc := p.closed _ p.center _ (mem_insert_of_mem h) a
  have wd := p.meet q hx hy ne hit (mem_erase.mpr ⟨a.ne.symm,wc⟩)
  have cnt (v : V) (T : Finset V) (t : Wheel G B v T) (o : v ∉ B) (k : w ∈ T) :
      degIn G B w + (if G.Adj w v then 1 else 0) = 2 := by
    rw [← degIn_insert_of_notMem o,← t.odd.2.2.2 w k]
    apply congrArg card
    exact Subset.antisymm (fun _ i => mem_anchors.mpr
      ⟨t.closed _ k _ (mem_anchors.mp i).1 (mem_anchors.mp i).2,(mem_anchors.mp i).2⟩)
      (filter_subset_filter _ t.sub)
  have c := cnt x C p hx wc
  rw [ite_eq_left a.symm] at c
  have d := cnt y D q hy wd
  by_contra n
  rw [ite_eq_right (fun r => n r.symm)] at d
  omega

theorem Wheel.adj (p : Wheel G B x C) (q : Wheel G B y D) (m : Minimum G)
    (hx : x ∉ B) (hy : y ∉ B) (ne : x ≠ y) (hit : ¬ Disjoint C D) : G.Adj x y := by
  obtain ⟨w,i,a⟩ := degIn_pos_iff.mp (show 0 < degIn G C x by rw [p.odd.2.2.2 _ p.center]; decide)
  have wb := p.contains hx i a.ne.symm
  have yw := p.joint q hx hy ne hit wb a
  have st := (p.swap _ i).2.1
  have vy : y ∈ ((insert x B).erase w)ᶜ := mem_compl.mpr (fun r =>
    hy ((mem_insert.mp (mem_erase.mp r).2).resolve_left ne.symm))
  have k := (st.cap m vy).1
  have d : degIn G B y = 2 := by
    have s : anchors G (insert y B) y = anchors G D y :=
      Subset.antisymm (fun _ t => mem_anchors.mpr
        ⟨q.closed _ q.center _ (mem_anchors.mp t).1 (mem_anchors.mp t).2,(mem_anchors.mp t).2⟩)
        (filter_subset_filter _ q.sub)
    rw [← degIn_insert_self (v := y),degIn,s]
    exact q.odd.2.2.2 _ q.center
  have l := BK9.GallaiForest.degIn_erase_lt (show w ∈ insert x B from mem_insert_of_mem wb) yw
  by_contra no
  rw [degIn_insert_of_notMem hx,ite_eq_right (fun r => no r.symm)] at l
  omega

def Diverges (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : Prop :=
  ∃ x ∈ dense G Bᶜ, ∃ y ∈ dense G Bᶜ, ∃ C D, Wheel G B x C ∧ Wheel G B y D ∧ Disjoint C D

theorem Ready.fork (b : Ready G B) (m : Minimum G) (p : Project G Bᶜ 6) :
    Diverges G B ∨
      removable G Bᶜ 6 = dense G Bᶜ ∧ G.IsNClique 6 (dense G Bᶜ) ∧
      ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ G.degree u = 9 ∧ G.degree v = 9 ∧
        ∀ x ∈ dense G Bᶜ, G.degree x = 9 ∧ G.Adj u x ∧ G.Adj v x := by
  by_cases d : Diverges G B
  · exact .inl d
  have cl : CliqueOn G (dense G Bᶜ) := by
    intro x i y j n
    obtain ⟨A,a⟩ := b.wheel m i
    obtain ⟨K,k⟩ := b.wheel m j
    exact a.adj k m (b.full m i).1 (b.full m j).1 n (fun h => d ⟨x,i,y,j,A,K,a,k,h⟩)
  obtain ⟨g,q⟩ := Budget.rigid p cl
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < (dense G Bᶜ).card by rw [q.card_eq]; decide)
  obtain ⟨A,a⟩ := b.wheel m i
  obtain ⟨xb,_,dx⟩ := b.full m i
  obtain ⟨u,r,v,s,n⟩ := one_lt_card.mp (show 1 < (anchors G B x).card from by
    change 1 < degIn G B x; omega)
  obtain ⟨ub,xu⟩ := mem_anchors.mp r
  obtain ⟨vb,xv⟩ := mem_anchors.mp s
  have full (w) (wb : w ∈ B) (e : G.Adj x w) :=
    (a.swap w (a.closed _ a.center _ (mem_insert_of_mem wb) e)).1
  refine .inr ⟨g,q,u,ub,v,vb,n,full _ ub xu,full _ vb xv,?_⟩
  intro y j
  refine ⟨(b.full m j).2.1,?_⟩
  by_cases e : x = y
  · subst y
    exact ⟨xu.symm,xv.symm⟩
  obtain ⟨K,k⟩ := b.wheel m j
  have t {w : V} := a.joint (w := w) k xb (b.full m j).1 e (fun h => d ⟨x,i,y,j,A,K,a,k,h⟩)
  exact ⟨(t ub xu).symm,(t vb xv).symm⟩

theorem split (m : Minimum G) (b : Ready G B) :
    (∃ Q ⊆ Bᶜ, G.IsNClique 7 Q) ∨
    (∃ C, Cluster G (dense G Bᶜ) C 6) ∧
      (Diverges G B ∨ ∃ Q, G.IsNClique 7 Q ∧ BK9.F.Full G Q ∧ (Q ∩ B).card = 1) := by
  rcases b.choice m with q|r
  · exact .inl q
  by_cases q : ∃ Q ⊆ Bᶜ, G.IsNClique 7 Q
  · exact .inl q
  refine .inr ⟨r,?_⟩
  rcases b.fork m ⟨b.bad m,b.six,fun _ h => (b.bound m h).2,fun _ i c => q ⟨_,i,c⟩⟩ with
    d|⟨_,k,u,h,_,_,_,f,_,s⟩
  · exact .inl d
  have inter : insert u (dense G Bᶜ) ∩ B = {u} := by
    ext v
    simp only [mem_insert,mem_inter,mem_singleton]
    exact ⟨fun p => p.1.resolve_right fun r => (b.full m r).1 p.2,
      fun e => ⟨.inl e,e ▸ h⟩⟩
  refine .inr ⟨_,k.insert (fun _ i => (s _ i).2.1),?_,by rw [inter,card_singleton]⟩
  intro v i
  rcases mem_insert.mp i with rfl|r
  · exact f
  exact (s _ r).1

end V5.B.Orbit

end

/-! ## Exchange.B.Three -/

section
namespace V5.B.Three

open Finset BK9 BK9.K6Free BK9.Reverse V5.B.Layers V5.B.Orbit

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C Q R T : Finset V} {x y v : V}

def Bare (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ Q, G.IsNClique 7 Q → ¬ F.Full G Q

def Triple (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ S : Finset (Finset V), S.card = 3 ∧ (S : Set (Finset V)).PairwiseDisjoint id ∧
    ∀ Q ∈ S, G.IsNClique 7 Q ∧ F.Pure G Q ∧ (Q.filter fun v => G.degree v = 9).card ≥ 6

def Stuck (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ B, Sparse G B → ∃ Q ⊆ Bᶜ, G.IsNClique 7 Q

theorem low (m : Minimum G) (z : Bare G) (q : G.IsNClique 7 Q) :
    ∃ x ∈ Q, G.degree x = 8 := by
  by_contra! n
  apply z Q q
  intro v hv
  have l := m.crit.le_degIn (mem_univ v)
  rw [degIn_univ] at l
  have := m.degree_le v
  have := n _ hv
  omega

theorem pure (m : Mule G) (z : Bare G) (q : G.IsNClique 7 Q) : F.Pure G Q := by
  have g := minimum_of_mule m
  rcases F.classify g q with p|k|⟨K,a,b,_,u,f⟩
  · exact p
  · obtain ⟨R,r,h⟩ := F.high_of_alternative g (.inl k)
    exact (z R r h).elim
  have each (v) (e : ∀ w ∈ K, G.Adj v w) : G.degree v = 8 := by
    obtain ⟨t,ht,d⟩ := low g z (u.core.insert e)
    rcases mem_insert.mp ht with rfl|k
    · exact d
    have := f t k
    omega
  exact (u.miss (m.low_adj (each a (fun _ w => (u.adj _ w).1))
    (each b (fun _ w => (u.adj _ w).2)) u.ne)).elim

omit [DecidableRel G.Adj] in
theorem contains (q : G.IsNClique 7 Q) (s : Q ⊆ Bᶜ) (r : x ∈ removable G Bᶜ 6) :
    x ∈ Q := by
  by_contra n
  obtain ⟨c,b,p⟩ := (mem_removable.mp r).2
  have sub : Q ⊆ Bᶜ.erase x := fun v h => mem_erase.mpr ⟨fun e => n (e ▸ h),s h⟩
  have := card_le_card_of_injOn (s := Q) (t := range 6) c
    (fun _ i => mem_range.mpr (b _ (sub i))) (fun _ i _ j e => by_contra fun d =>
      p _ (sub i) _ (sub j) (q.isClique i j d) e)
  rw [q.card_eq,card_range] at this
  contradiction

theorem sealed (m : Mule G) (a : Largest G B) (q : G.IsNClique 7 Q) (s : Q ⊆ Bᶜ)
    (i : x ∈ Q) (d : G.degree x = 8) :
    ∀ v ∈ Bᶜ, G.degree v = 8 → v ∈ Q := by
  intro v h e
  by_contra n
  have k : G.Adj x v := m.low_adj d e (fun l => n (l ▸ i))
  have t : insert v (Q.erase x) ⊆ anchors G Bᶜ x :=
    insert_subset (mem_anchors.mpr ⟨h,k⟩) (fun _ j =>
      mem_anchors.mpr ⟨s (mem_erase.mp j).2,q.isClique i (mem_erase.mp j).2 (mem_erase.mp j).1.symm⟩)
  have l := card_le_card t
  rw [card_insert_of_notMem (fun j => n (mem_erase.mp j).2),card_erase_of_mem i,q.card_eq] at l
  have := (a.cap (minimum_of_mule m) (s i)).1
  have := Orbit.degree G B x
  unfold degIn at *
  omega

theorem change (m : Minimum G) (s : Sparse G B) (h : x ∈ removable G Bᶜ 6)
    (d : degIn G B x = 2) (j : y ∈ B) (a : G.Adj x y) :
    Sparse G ((insert x B).erase y) ∧ y ∈ removable G ((insert x B).erase y)ᶜ 6 := by
  let L := insert x B
  have xb := mem_compl.mp (mem_removable.mp h).1
  have k : y ∈ L := mem_insert_of_mem j
  have w : y ∈ removable G L 2 := by
    apply low_propagates (s.block m h) (y := x) _ (by rw [degIn_insert_self,d]) k a
    exact mem_removable.mpr ⟨mem_insert_self ..,by rw [erase_insert xb]; exact s.two⟩
  obtain ⟨l,u⟩ := s.trade h w
  have p := e2_erase (G := G) k
  have dl : 2 ≤ degIn G L y := le_of_not_gt fun t =>
    s.block m h (colOn_of_degIn_lt (mem_removable.mp w).2 t)
  have f : e2 G L = e2 G B + 2 * 2 := by unfold L; rw [e2_insert xb,d]
  exact ⟨⟨l,fun _ g => by have := s.few _ g; change e2 G (L.erase y) ≤ _; omega⟩,u⟩

theorem leave (m : Mule G) (z : Bare G) (b : Largest G B) (q : G.IsNClique 7 Q)
    (s : Q ⊆ Bᶜ) (i : x ∈ Q) (j : y ∈ B)
    (a : Largest G ((insert x B).erase y)) (u : R ⊆ ((insert x B).erase y)ᶜ)
    (r : G.IsNClique 7 R) :
    Disjoint Q R ∧ (∀ v ∈ Bᶜ, G.degree v = 8 → v = x) ∧ G.degree x = 8 := by
  have g := minimum_of_mule m
  obtain ⟨p,t,d⟩ := low g z q
  obtain ⟨p',t',d'⟩ := low g z r
  have ne : x ≠ y := fun e => mem_compl.mp (s i) (e.symm ▸ j)
  have dis := F.pure_disjoint g q (pure m z q) r (by
    intro e
    exact mem_compl.mp (u (e ▸ i)) (mem_erase.mpr ⟨ne,mem_insert_self ..⟩))
  have one : ∀ v ∈ Bᶜ, G.degree v = 8 → v = x := by
    intro v h e
    by_contra n
    exact disjoint_left.mp dis (sealed m b q s t d v h e)
      (sealed m a r u t' d' v (mem_compl.mpr (fun k =>
        mem_compl.mp h ((mem_insert.mp (mem_erase.mp k).2).resolve_left n))) e)
  exact ⟨dis,one,one p (s t) d ▸ d⟩

theorem tight (m : Mule G) (z : Bare G) (u : Stuck G) (b : Sparse G B)
    (h : x ∈ removable G Bᶜ 6) (d : degIn G B x = 2) :
    G.degree x = 8 ∧ ∀ v ∈ Bᶜ, G.degree v = 8 → v = x := by
  obtain ⟨Q,s,q⟩ := u B b
  obtain ⟨y,j,a⟩ := degIn_pos_iff.mp (show 0 < degIn G B x by omega)
  obtain ⟨f,_⟩ := change (minimum_of_mule m) b h d j a
  obtain ⟨R,t,r⟩ := u _ f
  exact (leave m z b.toLargest q s (contains q s h) j f.toLargest t r).2.symm

theorem degree_six (m : Mule G) (z : Bare G) (u : Stuck G) (b : Sparse G B)
    (h : x ∈ removable G Bᶜ 6) : degIn G Bᶜ x = 6 := by
  have g := minimum_of_mule m
  have le : 6 ≤ degIn G Bᶜ x := le_of_not_gt fun t =>
    b.bad g (colOn_of_degIn_lt (mem_removable.mp h).2 t)
  have a := (b.bound g h).1
  have d := Orbit.degree G B x
  have := m.degree_le x
  by_cases e : degIn G B x = 2
  · have := (tight m z u b h e).1
    omega
  omega

theorem fixed (m : Mule G) (z : Bare G) (u : Stuck G) (b : Sparse G B)
    (s : Q ⊆ Bᶜ) (q : G.IsNClique 7 Q) :
    removable G Bᶜ 6 = Q ∧ (∀ v ∈ Q, degIn G Bᶜ v = 6) ∧
    ∃ x ∈ Q, G.degree x = 8 ∧ degIn G B x = 2 ∧
      ∀ v ∈ Bᶜ, G.degree v = 8 → v = x := by
  have g := minimum_of_mule m
  obtain ⟨y,h⟩ := b.six
  obtain ⟨x,i,k⟩ := low g z q
  have all : Q ⊆ removable G Bᶜ 6 := by
    intro v j
    by_cases e : y = v
    · exact e ▸ h
    exact low_propagates (b.bad g) h (degree_six m z u b h).le (s j)
      (q.isClique (contains q s h) j e)
  have d : degIn G B x = 2 := by
    have := degree_six m z u b (all i)
    have := Orbit.degree G B x
    omega
  exact ⟨Subset.antisymm (fun _ t => contains q s t) all,
    fun _ t => degree_six m z u b (all t),x,i,k,d,(tight m z u b (all i) d).2⟩

theorem point (m : Mule G) (z : Bare G) (u : Stuck G) (b : Sparse G B)
    (s : Q ⊆ Bᶜ) (q : G.IsNClique 7 Q) :
    G.IsNClique 7 Q ∧ F.Pure G Q ∧ (Q.filter fun v => G.degree v = 9).card ≥ 6 := by
  obtain ⟨_,_,x,i,_,_,one⟩ := fixed m z u b s q
  have sub : Q.erase x ⊆ Q.filter fun v => G.degree v = 9 := by
    intro v hv
    obtain ⟨ne,j⟩ := mem_erase.mp hv
    have l := (minimum_of_mule m).crit.le_degIn (mem_univ v)
    rw [degIn_univ] at l
    have := m.degree_le v
    have n : G.degree v ≠ 8 := fun e => ne (one v (s j) e)
    exact mem_filter.mpr ⟨j,by omega⟩
  have l := card_le_card sub
  rw [card_erase_of_mem i,q.card_eq] at l
  exact ⟨q,pure m z q,l⟩

theorem triangle (m : Mule G) (z : Bare G) (u : Stuck G) (b : Sparse G B)
    (s : Q ⊆ Bᶜ) (q : G.IsNClique 7 Q) :
    ∃ x ∈ Q, ∃ y ∈ B, ∃ v ∈ B, y ≠ v ∧ G.IsNClique 3 {x,y,v} ∧
      (∀ w, G.degree w = 8 ↔ w ∈ ({x,y,v} : Finset V)) ∧
      ∃ R T, y ∈ R ∧ v ∈ T ∧ Disjoint Q R ∧ Disjoint Q T ∧ Disjoint R T ∧
        ∀ K ∈ ({Q,R,T} : Finset (Finset V)), G.IsNClique 7 K ∧ F.Pure G K ∧
          (K.filter fun w => G.degree w = 9).card ≥ 6 := by
  have g := minimum_of_mule m
  obtain ⟨e,_,x,i,dx,d,one⟩ := fixed m z u b s q
  have h : x ∈ removable G Bᶜ 6 := e.symm ▸ i
  obtain ⟨y,v,n,eq⟩ := card_eq_two.mp (show (anchors G B x).card = 2 from d)
  have info {w : V} (j : w ∈ anchors G B x) :
      G.degree w = 8 ∧ ∃ R, w ∈ R ∧ Disjoint Q R ∧
        G.IsNClique 7 R ∧ F.Pure G R ∧ (R.filter fun t => G.degree t = 9).card ≥ 6 ∧
        ∀ t ∈ R, G.degree t = 8 → t = w := by
    obtain ⟨k,a⟩ := mem_anchors.mp j
    obtain ⟨f,l⟩ := change g b h d k a
    obtain ⟨R,t,r⟩ := u _ f
    obtain ⟨_,_,p,o,dp,_,only⟩ := fixed m z u f t r
    have pw : p = w := by
      by_contra ne
      have pn := mem_compl.mp (t o)
      exact disjoint_left.mp (leave m z b.toLargest q s i k f.toLargest t r).1
        (sealed m b.toLargest q s i dx p (mem_compl.mpr (fun r =>
          pn (mem_erase.mpr ⟨ne,mem_insert_of_mem r⟩))) dp) o
    subst p
    exact ⟨dp,R,o,(leave m z b.toLargest q s i k f.toLargest t r).1,
      r,pure m z r,(point m z u f t r).2.2,fun _ a => only _ (t a)⟩
  have ym : y ∈ anchors G B x := by rw [eq]; simp
  have vm : v ∈ anchors G B x := by rw [eq]; simp
  obtain ⟨yb,xy⟩ := mem_anchors.mp ym
  obtain ⟨vb,xv⟩ := mem_anchors.mp vm
  obtain ⟨dy,R,j,qr,r,pr,fr,yr⟩ := info ym
  obtain ⟨dv,T,k,qt,t,pt,ft,_⟩ := info vm
  have rt : Disjoint R T := F.pure_disjoint g r pr t (fun l => n (yr v (l.symm ▸ k) dv).symm)
  refine ⟨x,i,y,yb,v,vb,n,?_,?_,R,T,j,k,qr,qt,rt,?_⟩
  · have yv := m.low_adj dy dv n
    exact ⟨by
      intro p hp w hw ne
      simp only [SetLike.mem_coe,mem_insert,mem_singleton] at hp hw
      grind [SimpleGraph.Adj.symm],card_eq_three.mpr ⟨x,y,v,xy.ne,xv.ne,n,rfl⟩⟩
  · intro w
    constructor
    · intro a
      by_cases wb : w ∈ B
      · exact mem_insert_of_mem (eq ▸ (mem_anchors.mpr ⟨wb,m.low_adj dx a (fun l =>
          mem_compl.mp (s i) (l.symm ▸ wb))⟩ : w ∈ anchors G B x))
      exact mem_insert.mpr (.inl (one w (mem_compl.mpr wb) a))
    intro l
    simp only [mem_insert,mem_singleton] at l
    rcases l with rfl|rfl|rfl <;> assumption
  intro K l
  simp only [mem_insert,mem_singleton] at l
  rcases l with rfl|rfl|rfl
  · exact point m z u b s q
  · exact ⟨r,pr,fr⟩
  · exact ⟨t,pt,ft⟩

theorem triple (m : Mule G) (z : Bare G) (u : Stuck G) : Triple G := by
  obtain ⟨B,b⟩ := exists_ready (minimum_of_mule m)
  obtain ⟨Q,s,q⟩ := u _ b.toSparse
  obtain ⟨x,i,y,_,v,_,_,_,_,R,T,j,k,qr,qt,rt,all⟩ := triangle m z u b.toSparse s q
  have ne {X Y : Finset V} {w : V} (a : w ∈ X) (d : Disjoint X Y) : X ≠ Y :=
    fun e => disjoint_left.mp d a (e ▸ a)
  refine ⟨{Q,R,T},card_eq_three.mpr ⟨_,_,_,ne i qr,ne i qt,ne j rt,rfl⟩,?_,all⟩
  intro A ha D hd n
  simp only [SetLike.mem_coe,mem_insert,mem_singleton] at ha hd
  rcases ha with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;>
    first | exact (n rfl).elim | assumption | exact qr.symm | exact qt.symm | exact rt.symm

theorem split (m : Mule G) :
    (∃ Q, G.IsNClique 7 Q ∧ F.Full G Q) ∨ Triple G ∨
      ∃ B, Sparse G B ∧ Project G Bᶜ 6 ∧ ∃ C, Rings.Cluster G (dense G Bᶜ) C 6 := by
  by_cases z : Bare G
  case neg =>
    unfold Bare at z
    push Not at z
    exact .inl z
  by_cases u : Stuck G
  · exact .inr (.inl (triple m z u))
  unfold Stuck at u
  push Not at u
  obtain ⟨B,b,k⟩ := u
  have g := minimum_of_mule m
  have h : Project G Bᶜ 6 := ⟨b.bad g,b.six,fun _ i => (b.bound g i).2,k⟩
  exact .inr (.inr ⟨B,b,h,Rings.six h⟩)

end V5.B.Three

end

/-! ## Exchange.B.Thicket -/

section
namespace V5.B.Thicket

open Finset BK9 BK9.K6Free BK9.Reverse BK9.F BK9.F.Parts
open BK9.F.Credit

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b c : Board V} {P Q S T E L : Finset V} {p q x y z : V}

theorem noalt (m : Minimum G) (u : Three.Bare G) : ¬ F.Alternative G :=
  fun h => by obtain ⟨K,k,f⟩ := high_of_alternative m h; exact u K k f

theorem membership (g : Minimum G) (u : Three.Bare G) (t : Credit.Top G a b)
    (r : p ∈ removable G b.H 3) (h : Belongs G b.X p) : New G a p :=
  t.toDisplaced.new g (noalt g u) r h

theorem support (m : Mule G) (u : Three.Bare G) (t : Credit.Top G a b)
    (k : Credit.Group G b.X P) (s : S ⊆ P) (r : S ⊆ removable G b.H 3)
    (n : 2 ≤ S.card) : G.IsNClique 7 P ∧ S = P \ b.D := by
  have g := minimum_of_mule m
  have a := t.reach.ready.focus.stable
  have l : S ⊆ P \ b.D := fun _ h => mem_sdiff.mpr
    ⟨s h,mem_compl.mp (mem_removable.mp (r h)).1⟩
  have sz := k.old_count g a
  have c := (a.marks.nodes _ (k.trace g a.marks.nodes)).2.1
  have le := k.1.one g (show P ∩ b.D ⊆ P from inter_subset_left)
    (fun _ i _ j => c.isClique i j)
  have w : 4 ≤ ((P ∩ b.D) ∩ keys G P).card := by
    have := card_sdiff_add_card_inter (P ∩ b.D) (keys G P)
    rw [c.card_eq] at this
    omega
  have kl : 6 ≤ (keys G P).card := by
    have f : S ∪ ((P ∩ b.D) ∩ keys G P) ⊆ keys G P :=
      union_subset (fun _ i => (a.core g (r i) k (s i)).1) inter_subset_right
    have d : Disjoint S ((P ∩ b.D) ∩ keys G P) :=
      disjoint_left.mpr fun _ i j => (mem_sdiff.mp (l i)).2 (mem_inter.mp (mem_inter.mp j).1).2
    have := card_le_card f
    rw [card_union_of_disjoint d] at this
    omega
  have h : P ⊆ keys G P := by
    intro v i
    by_cases j : v ∈ keys G P
    · exact j
    obtain ⟨D,sD,nD⟩ := exists_subset_card_eq kl
    have q : G.IsNClique 7 (insert v D) :=
      (show G.IsNClique 6 D from ⟨fun _ h _ e => keys_clique G P _ (sD h) _ (sD e),nD⟩).insert
        (fun _ h => (mem_keys.mp (sD h)).2 v i (fun e => j (e.symm ▸ sD h)))
    by_contra bad
    have tip := k.1.two_tips i (fun h => bad (mem_keys.mpr ⟨i,h⟩))
    obtain ⟨z,x,ne⟩ := exists_mem_ne (show 1 < (P \ keys G P).card from tip) v
    obtain ⟨p,o⟩ := mem_sdiff.mp x
    have off : z ∉ insert v D := fun y => o (sD ((mem_insert.mp y).resolve_left ne))
    have lo := le_degIn_of_subset (G := G) (v := z) (subset_insert v D)
      (fun _ y => (mem_keys.mp (sD y)).2 z p (fun e => o (e.symm ▸ sD y)))
    have := Three.pure m u q z off
    omega
  have := k.small g (noalt g u) h
  have := card_le_card l
  exact ⟨⟨fun _ i _ j => keys_clique G P _ (h i) _ (h j),by omega⟩,eq_of_subset_of_card_le l (by omega)⟩

theorem earliest (g : Minimum G) (u : Three.Bare G) (t : Credit.Top G a b)
    (h : ∃ p ∈ removable G b.H 3, Belongs G b.X p) :
    ∃ P, Credit.Group G b.X P ∧ ∃ p ∈ P, p ∈ removable G b.H 3 ∧
      degIn G (removable G b.H 3 \ P) p ≤ 1 := by
  classical
  let R := removable G b.H 3
  let S := R.filter (Belongs G b.X)
  have new (p) (i : p ∈ S) := membership g u t (mem_filter.mp i).1 (mem_filter.mp i).2
  obtain ⟨x,r,m⟩ := h
  obtain ⟨p,i,_,_,L,e,d⟩ := first_in g new ⟨x,mem_filter.mpr ⟨r,m⟩⟩
  obtain ⟨rp,P,k,j⟩ := mem_filter.mp i
  have k₀ := (t.reach.agree.groups P).mpr k
  refine ⟨P,k,p,j,rp,?_⟩
  have f : Disjoint (anchors G (R \ P) p) L := by
    apply disjoint_left.mpr
    intro y w yl
    obtain ⟨o,a⟩ := mem_anchors.mp w
    obtain ⟨r,n⟩ := mem_sdiff.mp o
    by_cases q : Belongs G b.X y
    · exact disjoint_left.mp d (mem_erase.mpr ⟨a.ne.symm,mem_filter.mpr ⟨r,q⟩⟩) (e.sub yl)
    have y₀ := mt (t.reach.agree.groups.member y).mp q
    exact (t.extra g r y₀ e.start a).avoid e g a yl
  have v := e.bound g k₀ j f (sdiff_disjoint.mono_left (filter_subset ..))
  simpa [degIn,anchors,filter_filter] using v

theorem pair (m : Mule G) (u : Three.Bare G) (t : Credit.Top G a b)
    (k : Credit.Group G b.X P) (j : p ∈ P) (r : p ∈ removable G b.H 3)
    (h : degIn G (removable G b.H 3 \ P) p ≤ 1) :
    G.IsNClique 7 P ∧ P \ b.D ⊆ removable G b.H 3 ∧ degIn G b.H p = 4 := by
  have g := minimum_of_mule m
  have a := t.reach.ready.focus.stable
  have z := a.split.1.degree g r
  change 3 ≤ degIn G b.H p ∧ degIn G b.H p ≤ 4 at z
  let R := removable G b.H 3
  have count : 2 ≤ degIn G R p ∧ (degIn G b.H p = 3 → 3 ≤ degIn G R p) := by
    by_cases d : degIn G b.H p = 4
    · exact ⟨rem_neighbors (a.split.1.not_three g) r d,by omega⟩
    have f : 3 ≤ degIn G R p := by
      refine z.1.trans (card_le_card ?_)
      intro y w
      obtain ⟨i,e⟩ := mem_anchors.mp w
      exact mem_anchors.mpr ⟨low_propagates (a.split.1.not_three g) r (by omega) i e,e⟩
    exact ⟨by omega,fun _ => f⟩
  have d := degIn_union (G := G) (v := p) (show Disjoint (R ∩ P) (R \ P) from
    disjoint_sdiff.mono_left inter_subset_right)
  rw [show R ∩ P ∪ (R \ P) = R by ext; simp] at d
  have pp : p ∈ R ∩ P := mem_inter.mpr ⟨r,j⟩
  have c := card_le_card (show anchors G (R ∩ P) p ⊆ (R ∩ P).erase p from
    fun _ w => mem_erase.mpr ⟨(mem_anchors.mp w).2.ne.symm,(mem_anchors.mp w).1⟩)
  rw [card_erase_of_mem pp] at c
  change degIn G (R ∩ P) p ≤ _ at c
  change degIn G (R \ P) p ≤ 1 at h
  obtain ⟨q,eq⟩ := support m u t k (S := R ∩ P) inter_subset_right inter_subset_left (by omega)
  have sz := k.old_count g a
  rw [q.card_eq,← eq] at sz
  exact ⟨q,eq ▸ inter_subset_left,by
    by_contra v
    have := count.2 (by omega)
    omega⟩

theorem high (m : Mule G) (u : Three.Bare G) (t : Credit.Top G a b)
    (k : Credit.Group G b.X P) (j : p ∈ P) (r : p ∈ removable G b.H 3) :
    G.degree p ≠ 8 := by
  intro dp
  have g := minimum_of_mule m
  have s := t.reach.ready.focus.stable
  have v := k.five g s r j
  have d : Disjoint (P ∩ b.D) b.H := disjoint_compl_right.mono_left inter_subset_right
  have h := degIn_le_degree (G := G) (P ∩ b.D ∪ b.H) p
  rw [degIn_union d,v,dp] at h
  have n : degIn G b.H p = 3 := by
    have c := (s.split.1.degree g r).1
    change 3 ≤ degIn G b.H p at c
    omega
  have l : ∀ x ∈ anchors G b.H p, x ∈ removable G b.H 3 := by
    intro x i
    obtain ⟨p,e⟩ := mem_anchors.mp i
    exact low_propagates (s.split.1.not_three g) r n.le p e
  have w := membership g u t r ⟨_,k,j⟩
  obtain ⟨_,c,L,e⟩ := w.enter g
  have ka := (t.reach.agree.groups P).mpr k
  have kc := (e.walk.agree.groups P).mp ka
  have cover : anchors G b.H p \ P ⊆ a.D := by
    intro x i
    obtain ⟨o,xp⟩ := mem_sdiff.mp i
    by_cases b₀ : Belongs G b.X x
    · exact (membership g u t (l x o) b₀).1.1
    have f := (mem_anchors.mp o).2
    have no := (t.extra g (l _ o) (mt (t.reach.agree.groups.member x).mp b₀) w.1 f).avoid e g f
    have lo := e.min_deg
    have z := kc.five g e.walk.ready.focus.stable e.rem j
    have dis : Disjoint (P ∩ c.D) L := disjoint_compl_right.mono inter_subset_right e.sub
    have g₀ := degIn_le_degree (G := G) (insert x (P ∩ c.D ∪ L)) p
    rw [degIn_insert_of_notMem (by simp [xp,no]),ite_eq_left f,degIn_union dis,dp] at g₀
    omega
  have ksmall := k.small g (noalt g u) (k.height g s r j n)
  have c := k.old_count g s
  have sub : anchors G b.H p ∩ P ⊆ (P \ b.D).erase p := by
    intro x i
    obtain ⟨o,j⟩ := mem_inter.mp i
    obtain ⟨p,e⟩ := mem_anchors.mp o
    exact mem_erase.mpr ⟨e.ne.symm,mem_sdiff.mpr ⟨j,mem_compl.mp p⟩⟩
  have le := card_le_card sub
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨j,mem_compl.mp (mem_removable.mp r).1⟩)] at le
  have ct := card_sdiff_add_card_inter (anchors G b.H p) P
  change (anchors G b.H p).card = 3 at n
  have init := t.reach.choose_spec.start_ready.focus
  have cap := init.stable.split.cannot_add init.rem w.1.1
  have ee : 3 ≤ degIn G (a.H.erase a.y) p := by
    by_contra! lt
    apply cap
    exact colOn_of_degIn_lt (by
      rw [erase_insert (fun i => mem_compl.mp (mem_erase.mp i).2 w.1.1)]
      exact (mem_removable.mp init.rem).2) (by rwa [degIn_insert_self])
  have ex : Disjoint (P ∩ a.D) (anchors G b.H p \ P) := disjoint_sdiff.mono_left inter_subset_left
  have hi := degIn_mono (G := G) (union_subset (inter_subset_right (s₁ := P)) cover) p
  rw [degIn_union ex] at hi
  have cp := (init.stable.marks.nodes _ (ka.trace g init.stable.marks.nodes)).2.1
  have fp := clique_deg cp (mem_inter.mpr ⟨j,w.1.1⟩)
  have lo := le_degIn_of_subset (G := G) (v := p) (Subset.refl (anchors G b.H p \ P))
    (fun _ i => (mem_anchors.mp (mem_sdiff.mp i).1).2)
  have ge := ee.trans (degIn_mono (erase_subset ..) p)
  have t := Orbit.degree G a.D p
  change 3 ≤ degIn G a.Dᶜ p at ge
  omega

structure Snag (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V)
    (P : Finset V) (p : V) : Prop where
  group : Credit.Group G b.X P
  seven : G.IsNClique 7 P
  pair : P \ b.D ⊆ removable G b.H 3
  here : p ∈ P
  rem : p ∈ removable G b.H 3
  four : degIn G b.H p = 4
  cost : degIn G (removable G b.H 3 \ P) p ≤ 1
  old : ∀ v ∈ P, G.degree v = 8 → v ∈ a.H ∧ v ∈ b.D

theorem snag (m : Mule G) (u : Three.Bare G) (t : Credit.Top G a b)
    (h : ∃ p ∈ removable G b.H 3, Belongs G b.X p) :
    ∃ P p, Snag G a b P p := by
  have g := minimum_of_mule m
  obtain ⟨P,k,p,j,r,c⟩ := earliest g u t h
  obtain ⟨q,both,d⟩ := pair m u t k j r c
  refine ⟨P,p,k,q,both,j,r,d,c,?_⟩
  intro v hv dv
  have vd : v ∈ b.D := by_contra fun n =>
    high m u t k hv (both (mem_sdiff.mpr ⟨hv,n⟩)) dv
  refine ⟨mem_compl.mpr ?_,vd⟩
  intro va
  obtain ⟨Q,E,Z,f,eq,tr,mv⟩ := t.reach.ready.marked g r k j
  have full := (f.full (by rw [Board.outside (b := b) r]; exact t.reach.ready.focus.stable)
    g (by rw [Board.outside (b := b) r];exact r)
    (by rw [Board.outside (b := b) r];exact ne_of_eq_of_ne d (by decide))).1
  have key := mem_keys.mpr (show v ∈ P ∧ ∀ w ∈ P, w ≠ v → G.Adj w v from
    ⟨hv,fun _ i => q.isClique i hv⟩)
  have e : v ∈ E := by
    rw [full,← eq]
    exact mem_inter.mpr ⟨(mem_erase.mp (show v ∈ Q.erase p by
      rw [← tr]; exact mem_inter.mpr ⟨hv,vd⟩)).2,key⟩
  have st := mv v e
  have top := t.move st (membership g u t r ⟨P,k,j⟩).1 ⟨va,P,(t.reach.agree.groups P).mpr k,hv⟩
  exact high m u top ((st.agree.groups P).mp k) hv st.toH dv

theorem clean (m : Mule G) (u : Three.Bare G) (t : Credit.Top G a b) :
    (∃ P p, Snag G a b P p) ∨ ∃ Q, Credit.Clean G b.X b.H Q := by
  have g := minimum_of_mule m
  by_cases h : ∃ p ∈ removable G b.H 3, Belongs G b.X p
  · exact .inl (snag m u t h)
  push Not at h
  have s := t.reach.ready.focus.stable
  have r := t.reach.ready.focus.rem
  have d : ∀ v ∈ removable G b.H 3, degIn G b.H v = 3 :=
    fun v h' => (s.low g h' (h _ h')).1
  obtain ⟨Q,i,_,c,l⟩ := tight_clique (k := 3) le_rfl (mem_removable.mp r).1
    (s.split.1.not_three g) (mem_removable.mp r).2 (d _ r)
    (fun _ hv hc => (d _ (mem_removable.mpr ⟨hv,hc⟩)).le)
  have q : Block G b.H Q := ⟨i,c,l⟩
  exact .inr ⟨Q,q,fun _ hx => h _ (q.rem s.split.1 g hx)⟩

def Regular (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) : Prop :=
  Credit.Ready G a ∧ ∀ b, Credit.Top G a b → ∃ Q, Credit.Clean G b.X b.H Q

def Twins (G : SimpleGraph V) : Prop :=
  ∃ P Q, G.IsNClique 7 P ∧ G.IsNClique 7 Q ∧ Disjoint P Q

theorem split (m : Mule G) (u : Three.Bare G) : (∃ a, Regular G a) ∨ Twins G := by
  classical
  have g := minimum_of_mule m
  obtain ⟨a,r⟩ := Credit.ready_exists g
  by_cases z : Regular G a
  · exact .inl ⟨a,z⟩
  obtain ⟨b,t,no⟩ := not_forall.mp (show ¬ ∀ b, Credit.Top G a b →
    ∃ Q, Credit.Clean G b.X b.H Q from fun h => z ⟨r,h⟩) |>.imp fun _ h => not_imp.mp h
  obtain ⟨P,p,s⟩ := (clean m u t).resolve_right no
  by_cases w : Regular G b
  · exact .inl ⟨b,w⟩
  obtain ⟨c,l,bad⟩ := not_forall.mp (show ¬ ∀ c, Credit.Top G b c →
    ∃ Q, Credit.Clean G c.X c.H Q from fun h => w ⟨t.reach.ready,h⟩) |>.imp fun _ h => not_imp.mp h
  obtain ⟨Q,q,h⟩ := (clean m u l).resolve_right bad
  obtain ⟨x,xp,d⟩ := Three.low g u s.seven
  have ne : P ≠ Q := fun e =>
    mem_compl.mp (h.old x (e ▸ xp) d).1 (s.old x xp d).2
  exact .inr ⟨P,Q,s.seven,h.seven,F.pure_disjoint g s.seven (Three.pure m u s.seven) h.seven ne⟩

end V5.B.Thicket

end

/-! ## Exchange.B.Orchard -/

section
namespace V5.B.Orchard

open Finset BK9 BK9.K6Free BK9.Reverse BK9.F BK9.F.Credit V5.B.Thicket

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b c : Board V} {J P Q S T W E L : Finset V} {p q x y z : V}

omit [Fintype V] in
theorem trim (p : Projected G J) :
    ∃ L ⊆ J, Projected G L ∧ highs G L ⊆ highs G J ∧ ∀ v ∈ L, 5 ≤ degIn G L v := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases h : ∀ v ∈ J, 5 ≤ degIn G J v
    · exact ⟨J,Subset.rfl,p,Subset.rfl,h⟩
    push Not at h
    obtain ⟨v,i,l⟩ := h
    have bad : ¬ ColOn G (J.erase v) 5 := fun c => p.bad (colOn_of_degIn_lt c l)
    have lifts (w) (k : w ∈ removable G (J.erase v) 5) : w ∈ removable G J 5 := by
      obtain ⟨j,c⟩ := mem_removable.mp k
      exact mem_removable.mpr ⟨(mem_erase.mp j).2,colOn_of_degIn_lt
        (by rw [erase_right_comm];exact c) ((degIn_mono (erase_subset ..) _).trans_lt l)⟩
    obtain ⟨x,r⟩ := p.hole
    have r' : x ∈ removable G (J.erase v) 5 :=
      mem_removable.mpr ⟨mem_erase.mpr ⟨by rintro rfl;exact bad (mem_removable.mp r).2,
        (mem_removable.mp r).1⟩,(mem_removable.mp r).2.mono (erase_subset_erase x (erase_subset ..))⟩
    obtain ⟨L,s,q,h,t⟩ := ih (J.erase v) (erase_ssubset i)
      ⟨bad,⟨x,r'⟩,fun _ k => (degIn_mono (erase_subset ..) _).trans (p.deg _ (lifts _ k)),
        fun _ k => p.free _ (k.trans (erase_subset ..))⟩
    refine ⟨L,s.trans (erase_subset ..),q,h.trans ?_,t⟩
    intro w k
    obtain ⟨a,b,d⟩ := mem_highs.mp k
    have r := lifts w (mem_removable.mpr ⟨a,b⟩)
    exact mem_highs.mpr ⟨(mem_removable.mp r).1,(mem_removable.mp r).2,
      le_antisymm (p.deg _ r) (d ▸ degIn_mono (erase_subset v J) w)⟩

def Range (G : SimpleGraph V) [DecidableRel G.Adj] (J E : Finset V) : Prop :=
  (∃ L ⊆ J, Projected G L ∧ E = highs G L ∧ ∀ w ∈ L, 5 ≤ degIn G L w ∧ degIn G J w ≤ 6) ∨
  ∃ K ⊆ J, G.IsNClique 6 K ∧ E ⊆ K ∧ 4 ≤ E.card

omit [Fintype V] in
theorem narrow (m : Credit.Menu G J y E) : ∃ T ⊆ E, Range G J T := by
  rcases m with ⟨Z,s,_,p,rfl⟩|⟨Q,k,q,t,_,l⟩
  · obtain ⟨L,u,a,h,d⟩ := trim p
    exact ⟨_,h,Or.inl ⟨_,u.trans sdiff_subset,a,rfl,fun w i => ⟨d _ i,s.cap _ (sdiff_subset (u i))⟩⟩⟩
  exact ⟨E,Subset.rfl,Or.inr ⟨_,k,q,t,l⟩⟩

theorem regain (u : Three.Bare G) (a : Label G T (roof G Q)) (b : Active G Q)
    (block : Block G (J.erase z)ᶜ Q) (hz : z ∈ Q) (outside : z ∉ T)
    (m : MaxSplit G (J.erase z)) (g : Minimum G)
    (r : z ∈ removable G (J.erase z)ᶜ 3) (menu : Range G J E) (e : z ∈ E) :
    ∃ p ∈ T, Permitted G univ Q p := by
  have i := card_le_card (union_subset a.sub b.inside)
  have l := card_union_add_card_inter T Q
  rw [a.three.card_eq,b.four.card_eq] at l
  by_cases h : 3 ≤ (T ∩ Q).card
  · obtain ⟨v,hv,w⟩ := b.release3 g inter_subset_right h
    exact ⟨v,(mem_inter.mp hv).1,w⟩
  by_cases n : (roof G Q).card = 5
  · obtain ⟨v,hv,w⟩ := b.release2 g inter_subset_right (by omega : 2 ≤ (T ∩ Q).card) n
    exact ⟨v,(mem_inter.mp hv).1,w⟩
  rcases a.large b (by omega) with big|s
  case inr => exact b.release3 g s (by rw [a.three.card_eq])
  obtain ⟨p,tp,pq⟩ := not_disjoint_iff.mp (show ¬ Disjoint T Q from
    fun d => noalt g u (disjoint_return g a b d))
  refine ⟨p,tp,pq,.inl (fun w v => ?_)⟩
  have ne : z ≠ p := fun h => outside (h.symm ▸ tp)
  rcases menu with ⟨L,k,_,rfl,d⟩|⟨L,s,c,t,_⟩
  · obtain ⟨wj,f⟩ := block.witness_low hz pq ne v m g (k (mem_highs.mp e).1) r
    obtain ⟨zl,_,dz⟩ := mem_highs.mp e
    have eq : anchors G L z = anchors G J z := eq_of_subset_of_card_le (filter_subset_filter _ k)
      (show degIn G J z ≤ degIn G L z by rw [dz]; exact (d z zl).2)
    have wl : w ∈ L := (mem_anchors.mp (show w ∈ anchors G L z by
      rw [eq]; exact mem_anchors.mpr ⟨wj,(v.2.2.2 z hz ne).symm⟩)).1
    exact (Nat.not_succ_le_self 4) ((d w wl).1.trans ((degIn_mono k w).trans f))
  obtain ⟨K,f,q⟩ := big
  have d : Disjoint (Q.erase z) (K ∩ L) :=
    disjoint_left.mpr fun x hx hm => mem_compl.mp (block.sub (mem_erase.mp hx).2)
      (mem_erase.mpr ⟨(mem_erase.mp hx).1,s (mem_inter.mp hm).2⟩)
  have le := card_le_card (union_subset ((erase_subset z Q).trans q)
    (inter_subset_left (s₂ := L)))
  rw [card_union_of_disjoint d,card_erase_of_mem hz,b.four.card_eq,f.card_eq] at le
  have := Parts.four g f c (fun o => disjoint_left.mp o (q hz) (t e))
  omega

def Root (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) (x : V) :=
  ∃ T ∈ Credit.tags G a.X a.U, x ∈ T ∧ ∃ S, Label G T S

structure Final (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V) : Prop
    extends Credit.Top G a b where
  few : ∀ c, Credit.Top G a c → Reverse.count (Root G a) b.U ≤ Reverse.count (Root G a) c.U

theorem final_exists (r : Credit.Ready G a) : ∃ b, Final G a b := by
  classical
  obtain ⟨v,h⟩ := r.top
  let S := univ.filter (Credit.Top G a)
  have p : v ∈ S := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨b,u,m⟩ := exists_min_image S (fun b => Reverse.count (Root G a) b.U) ⟨v,p⟩
  exact ⟨b,(mem_filter.mp u).2,fun c t => m c (mem_filter.mpr ⟨mem_univ _,t⟩)⟩

theorem Final.decrease (l : Final G a b) (t : Credit.Top G a c)
    (hz : z ∈ c.H) (h : b.U = c.H.erase z)
    (p : Root G a c.y) : Root G a z := by
  have cy := (mem_removable.mp t.reach.ready.focus.rem).1
  have k := l.few c t
  rw [h] at k
  change _ ≤ Reverse.count (Root G a) (c.H.erase c.y) at k
  have d := count_swap (Root G a) hz
  have e := count_swap (Root G a) (show c.y ∈ c.H from cy)
  by_contra o
  simp [p,o] at d e
  omega

theorem clear (g : Minimum G) (a₀ : Regular G a) (t : Credit.Top G a b) :
    ¬ Credit.Touch G a.X b.y ∧ ¬ Belongs G b.X b.y := by
  obtain ⟨Q,u⟩ := a₀.2 b t
  have h := u.toBlock.contains t.reach.ready.focus.rem
  exact ⟨mt (t.reach.agree.groups.touch _).mp
    (u.clear t.reach.ready.focus.stable g h),u.free _ h⟩

theorem Final.origin (l : Final G a b) (g : Minimum G) (f : Three.Bare G) (a₀ : Regular G a)
    {D : Finset V} (w : Credit.Play G b D) (menu : Range G b.J E) (sE : E ⊆ D)
    (h : z ∈ E) (u : ¬ Credit.Charged G a z) : Root G a z := by
  obtain ⟨x,s⟩ := w.enter g (sE h)
  have y := (clear g a₀ l.toTop).1
  have fy : ¬ Credit.Fresh G a b.y := fun v => y v.2.2
  have t := l.toTop.keep s w.free fy u
  obtain ⟨Q,q⟩ := a₀.2 _ t
  have p := t.reach.ready.focus.use Q q
  obtain ⟨st,r,_,eq⟩ := w.arrival g (sE h)
  have zq := q.toBlock.contains r
  have ac := Credit.active q.toBlock st g q.free
  have tag := q.tag st g zq
  have lab := (w.release g (sE h) q p).1
  have pres : Credit.Present G b (roof G Q) :=
    ⟨Q.erase z,Credit.mem_tags.mpr (by rw [eq]; exact tag),lab⟩
  obtain ⟨T,ts,tl⟩ := (l.reach.agree.labels _).mpr pres
  by_contra no
  have outside : z ∉ T := fun v => no ⟨T,ts,v,_,tl⟩
  obtain ⟨v,vt,vp⟩ := regain f tl ac q.toBlock zq outside st.split g r menu h
  have step := (w.release g (sE h) q vp).2
  have k := l.toTop.keep step w.free fy u
  have old : Root G a v := ⟨T,ts,vt,_,tl⟩
  exact no (l.decrease k (mem_removable.mp r).1 eq old)

theorem reference (t : Credit.Tag G a.X a.U T) (tx : x ∈ T)
    (hz : Root G a z ∨ Credit.Charged G a z) (e : G.Adj x z)
    (g : Minimum G) (h : Credit.Ready G a) : z ∈ T := by
  rcases hz with ⟨S,s,ys,_⟩|⟨⟨v,_,p,m,adj⟩,_⟩
  · exact t.closed _ tx _ ((Credit.mem_tags.mp s).sub ys) e
  have yn : z ≠ a.y := by
    rintro rfl
    by_cases old : Credit.Tag G a.X a.H T
    · have zt := old.closed x tx _ v e
      exact old.clear _ zt ⟨p,m.2,adj⟩
    have q := t.complete h.focus.rem h.focus.stable g old
    exact q.clear h.focus.stable g (mem_insert_self ..) ⟨p,m.2,adj⟩
  exact t.closed _ tx _ (mem_erase.mpr ⟨yn,v⟩) e

theorem size (m : Mule G) (u : Three.Bare G) (l : Label G T S) (r : Label G W S)
    (d : Disjoint T W) : S.card ≤ 7 := by
  let K := T ∪ W
  have s : K ⊆ S := union_subset l.sub r.sub
  have all (x) (i : x ∈ S) (v) (j : v ∈ K) (n : x ≠ v) : G.Adj x v :=
    (mem_union.mp j).elim (fun a => l.universal a i n) (fun a => r.universal a i n)
  have q : G.IsNClique 6 K :=
    ⟨fun x i => all x (s i),by rw [show K = T ∪ W from rfl,card_union_of_disjoint d,
      l.three.card_eq,r.three.card_eq]⟩
  by_contra! big
  obtain ⟨x,i,n⟩ := exists_mem_notMem_of_card_lt_card (show K.card < S.card by
    rw [q.card_eq]; omega)
  have f := q.insert (a := x) fun v j => all x i v j (fun e => n (e.symm ▸ j))
  obtain ⟨v,k,o⟩ := exists_mem_notMem_of_card_lt_card (show (insert x K).card < S.card by
    rw [f.card_eq];omega)
  have lo := le_degIn_of_subset (G := G) (v := v) (subset_insert x K)
    (fun _ j => all v k _ j (fun e => o (mem_insert_of_mem (e.symm ▸ j))))
  have := Three.pure m u f v o
  rw [q.card_eq] at lo
  omega

theorem impossible (m : Mule G) (u : Three.Bare G) (a₀ : Regular G a) : False := by
  classical
  have g := minimum_of_mule m
  obtain ⟨b,l⟩ := final_exists a₀.1
  obtain ⟨D,w⟩ := l.reach.ready.play g (clear g a₀ l.toTop).2
  obtain ⟨E,sE,h⟩ := narrow w.opt.menu
  let C := E.filter (Credit.Charged G a)
  have paths : Paths G C := ((w.alone g l.reach).mono ((filter_subset ..).trans sE)).paths g
    (fun _ hx => (mem_filter.mp hx).2)
  have cases' (v : V) (hv : v ∈ E) : Root G a v ∨ Credit.Charged G a v :=
    or_iff_not_imp_right.mpr (l.origin g u a₀ w h sE hv)
  have get (x : V) (hx : x ∈ E) (n : x ∉ C) :
      ∃ T, G.IsNClique 3 T ∧ x ∈ T ∧ Disjoint T C ∧
        (∀ i ∈ T, ∀ j ∈ E, G.Adj i j → j ∈ T) ∧
        ∀ L ⊆ b.J, T ⊆ L → Settled G L T := by
    obtain ⟨T,t,xt,S,lab⟩ := (cases' _ hx).resolve_right (fun z => n (mem_filter.mpr ⟨hx,z⟩))
    have tag := Credit.mem_tags.mp t
    refine ⟨T,lab.three,xt,?_,fun i it v hv e => reference tag it (cases' _ hv) e g a₀.1,?_⟩
    · exact disjoint_left.mpr fun v i j => tag.clear v i (mem_filter.mp j).2.1.touch
    intro L lj sub
    obtain ⟨W,hW,ll⟩ := (l.reach.agree.labels S).mp ⟨T,t,lab⟩
    have dj : Disjoint L W := by
      apply disjoint_left.mpr
      intro y hy hw
      have v : y ∈ b.H.erase b.y := (Credit.mem_tags.mp hW).sub hw
      rw [Board.opened (b := b) l.reach.ready.focus.rem] at v
      exact mem_compl.mp v (lj hy)
    exact ⟨S,W,lab,ll,dj,fun _ _ _ => size m u lab ll (dj.mono_left sub)⟩
  rcases h with ⟨L,s,p,rfl,_⟩|⟨Q,_,q,j,large⟩
  · have c : Cover G L C := by
      refine ⟨paths,filter_subset ..,?_⟩
      intro x i k
      obtain ⟨T,r,o,d,a,f⟩ := get x i k
      exact ⟨T,r,o,d,a,fun b => f L s (b.trans (fun _ h => (mem_highs.mp h).1))⟩
    exact noalt g u (c.alt m p)
  have cl : CliqueOn G E := fun _ i _ k => q.isClique (j i) (j k)
  obtain ⟨x,i,k⟩ := not_subset.mp (show ¬ E ⊆ C from
    fun s => paths.no_clique s (by omega) cl)
  obtain ⟨T,r,o,_,d,_⟩ := get x i k
  have sub : E ⊆ T := by
    intro y h
    by_cases n : x = y
    · exact n ▸ o
    exact d x o y h (cl _ i _ h n)
  have := card_le_card sub
  rw [r.card_eq] at this
  omega

theorem twins (m : Mule G) (u : Three.Bare G) : Thicket.Twins G :=
  (Thicket.split m u).resolve_left (fun ⟨_,h⟩ => impossible m u h)

theorem minimum (m : Mule G) :
    (∃ Q, G.IsNClique 7 Q ∧ F.Full G Q) ∨
    ∃ P Q, G.IsNClique 7 P ∧ G.IsNClique 7 Q ∧ F.Pure G P ∧ F.Pure G Q ∧ Disjoint P Q ∧
      ∃ x ∈ P, ∃ y ∈ Q, G.degree x = 8 ∧ G.degree y = 8 ∧ G.Adj x y := by
  by_cases u : Three.Bare G
  case neg =>
    unfold Three.Bare at u
    push Not at u
    exact .inl u
  obtain ⟨P,Q,p,q,d⟩ := twins m u
  obtain ⟨x,i,r⟩ := Three.low (minimum_of_mule m) u p
  obtain ⟨y,j,s⟩ := Three.low (minimum_of_mule m) u q
  exact .inr ⟨P,Q,p,q,Three.pure m u p,Three.pure m u q,d,x,i,y,j,r,s,
    m.low_adj r s (fun e => disjoint_left.mp d (e ▸ i) j)⟩

end V5.B.Orchard

end

/-! ## Exchange.B.Glade -/

section
namespace V5.B.Glade

open Finset BK9 BK9.K6Free BK9.Reverse BK9.F BK9.F.Parts
open BK9.F.Credit V5.B.Thicket V5.B.Orchard

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b c : Board V} {I P Q S T E L : Finset V} {p q x y z v : V}

structure Base (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V)
    (I : Finset V) (v : V) : Prop where
  ready : Credit.Ready G a
  sub : I ⊆ a.H
  grp : ∀ p ∈ I, Belongs G a.X p
  rem : v ∈ removable G a.H 3
  touch : Credit.Touch G a.X v

def Spent (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) (v x : V) : Prop :=
  Credit.Charged G a x ∨ x = v ∧ ¬ Belongs G a.X x

theorem info (d : Base G a I v) (h : Spent G a v x) :
    x ∈ a.H ∧ ¬ Belongs G a.X x ∧ Credit.Touch G a.X x :=
  h.elim (fun m => ⟨m.1.1,m.1.2.1,m.1.touch⟩) (fun m =>
    ⟨m.1.symm ▸ (mem_removable.mp d.rem).1,m.2,m.1.symm ▸ d.touch⟩)

theorem paths (g : Minimum G) (d : Base G a I v) (l : Alone G a T)
    (h : ∀ x ∈ T, Spent G a v x) : Paths G T := by
  classical
  let C := T.filter (Credit.Charged G a)
  have p : Paths G C := (l.mono (filter_subset ..)).paths g (fun _ i => (mem_filter.mp i).2)
  have separate (x) (i : x ∈ T) (n : x ∉ C) (y) (j : y ∈ T) (e : G.Adj x y) : False := by
    obtain ⟨rfl,o⟩ := (h x i).resolve_left (fun m => n (mem_filter.mpr ⟨i,m⟩))
    obtain ⟨⟨f,u,z,r,b⟩,_⟩ := (h y j).resolve_right (fun m => e.ne m.1.symm)
    have s := d.ready.focus.stable
    have m := low_propagates (s.split.1.not_three g) d.rem (s.low g d.rem o).1.le f e
    exact mem_compl.mp (mem_removable.mp (s.contacts g m u r.2 b)).1 r.1
  have incl (x) (i : x ∈ T) : anchors G T x ⊆ anchors G C x := by
    intro y t
    obtain ⟨j,e⟩ := mem_anchors.mp t
    exact mem_anchors.mpr ⟨by_contra fun n => separate y j n x i e.symm,e⟩
  have zero (x) (i : x ∈ T) (o : x ∉ C) : degIn G T x = 0 := by
    by_contra! n
    obtain ⟨y,j,e⟩ := degIn_pos_iff.mp (Nat.pos_of_ne_zero n)
    exact separate x i o y j e
  constructor
  · intro x i
    by_cases m : x ∈ C
    · exact (card_le_card (incl x i)).trans (p.1 _ m)
    rw [zero x i m];decide
  intro S s k
  by_cases c : S ⊆ C
  · exact p.2 S c k
  obtain ⟨x,i,n⟩ := not_subset.mp c
  exact ⟨x,i,by have := degIn_mono (G := G) s x; rw [zero _ (s i) n] at this; omega⟩

structure Wide (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V)
    (I : Finset V) (b : Board V) : Prop where
  reach : Credit.Reaches G a b
  sub : I ⊆ b.H
  orig : ∀ c, Credit.Reaches G a c → I ⊆ c.H →
    Reverse.count (Credit.Original G a) c.H ≤ Reverse.count (Credit.Original G a) b.H

structure Best (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V)
    (I : Finset V) (v : V) (b : Board V) : Prop extends Wide G a I b where
  base : Base G a I v
  fresh : ∀ c, Wide G a I c → Reverse.count (Credit.Fresh G a) c.H ≤ Reverse.count (Credit.Fresh G a) b.H
  charge : ∀ c, Wide G a I c → Reverse.count (Credit.Fresh G a) b.H ≤ Reverse.count (Credit.Fresh G a) c.H →
    Reverse.count (Spent G a v) b.H ≤ Reverse.count (Spent G a v) c.H

theorem start (d : Base G a I v) : ∃ b, Best G a I v b := by
  classical
  let B := univ.filter fun b => Credit.Reaches G a b ∧ I ⊆ b.H
  have m : a ∈ B := mem_filter.mpr ⟨mem_univ _,⟨0,Credit.Walk.start d.ready⟩,d.sub⟩
  obtain ⟨z,zb,o⟩ := exists_max_image B (fun b => Reverse.count (Credit.Original G a) b.H) ⟨a,m⟩
  have u : Wide G a I z := ⟨(mem_filter.mp zb).2.1,(mem_filter.mp zb).2.2,
    fun c h s => o _ (mem_filter.mpr ⟨mem_univ _,h,s⟩)⟩
  let C := univ.filter (Wide G a I)
  have vc : z ∈ C := mem_filter.mpr ⟨mem_univ _,u⟩
  obtain ⟨w,wc,f⟩ := exists_max_image C (fun b => Reverse.count (Credit.Fresh G a) b.H) ⟨z,vc⟩
  let D := C.filter (fun b => Reverse.count (Credit.Fresh G a) w.H ≤ Reverse.count (Credit.Fresh G a) b.H)
  have wd : w ∈ D := mem_filter.mpr ⟨wc,le_rfl⟩
  obtain ⟨b,bd,i⟩ := exists_min_image D (fun b => Reverse.count (Spent G a v) b.H) ⟨w,wd⟩
  obtain ⟨bc,l⟩ := mem_filter.mp bd
  exact ⟨b,(mem_filter.mp bc).2,d,fun c h => (f _ (mem_filter.mpr ⟨mem_univ _,h⟩)).trans l,
    fun c h e => i _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,l.trans e⟩)⟩

theorem Best.stays (t : Best G a I v b) (s : Credit.Step G b c y z)
    (n : y ∉ I) : I ⊆ c.H :=
  fun x i => t.reach.choose_spec.old s (.inl (t.base.grp x i)) (t.sub i) (fun e => n (e ▸ i))

theorem Best.keeps (t : Best G a I v b) (s : Credit.Step G b c y z)
    (h : ¬ Belongs G b.X y) : Wide G a I c := by
  have l : ¬ Credit.Original G a y := fun e => h ((t.reach.agree.groups.member _).mp e.2)
  have u : ¬ Credit.Original G a z := fun e =>
    h (s.kind.mpr (((t.reach.step s).agree.groups.member _).mp e.2))
  have n : y ∉ I := fun i => h ((t.reach.agree.groups.member _).mp (t.base.grp _ i))
  exact ⟨t.reach.step s,t.stays s n,fun d r i => (t.orig d r i).trans
    (s.tie t.reach (P := Credit.Original G a) (fun _ h => .inl h.2) (iff_of_false l u)).le⟩

theorem Best.keep (t : Best G a I v b) (s : Credit.Step G b c y z)
    (h : ¬ Belongs G b.X y) (fy : ¬ Credit.Fresh G a y) (cz : ¬ Spent G a v z) :
    Best G a I v c := by
  have d := t.keeps s h
  have no : ¬ Credit.Fresh G a z := fun u =>
    (s.up t.reach (P := Credit.Fresh G a) (fun _ h => .inr h.2.2) fy u).not_ge (t.fresh _ d)
  have e := s.tie t.reach (P := Credit.Fresh G a) (fun _ h => .inr h.2.2) (iff_of_false fy no)
  have wa : ∀ x, Spent G a v x → Watches G a.X x := fun _ k => .inr (info t.base k).2.2
  have n : ¬ Spent G a v y := fun u => (s.down t.reach wa u cz).not_ge (t.charge _ d e.le)
  have k := s.tie t.reach wa (iff_of_false n cz)
  exact ⟨d,t.base,fun _ w => (t.fresh _ w).trans e.le,
    fun _ w l => k.ge.trans (t.charge _ w (e.le.trans l))⟩

theorem Best.no (t : Best G a I v b) (g : Minimum G) (r : x ∈ removable G b.H 3) :
    ¬ Spent G a v x := by
  intro h
  obtain ⟨hx,o,touch⟩ := info t.base h
  have al := t.reach.agree.groups
  have step := t.reach.ready.repoint g r (.inr ((al.touch x).mp touch))
  have k : Best G a I v ⟨b.D,b.X,x⟩ := ⟨⟨t.reach.step step,t.sub,t.orig⟩,t.base,t.fresh,t.charge⟩
  obtain ⟨E,w⟩ := step.target.play g (fun u => o ((al.member _).mpr u))
  apply w.opt.menu.no_paths
  apply paths g t.base (w.alone g k.reach)
  intro z m
  by_contra no
  obtain ⟨v,s⟩ := w.enter g m
  have l := k.keep s w.free (fun j => mem_compl.mp hx j.1) no
  have d := s.down k.reach (fun _ f => .inr (info t.base f).2.2) h no
  exact d.not_ge (k.charge _ l.toWide (l.fresh _ k.toWide))

theorem Best.extra (t : Best G a I v b) (g : Minimum G) (r : x ∈ removable G b.H 3)
    (n : ¬ Belongs G a.X x) (p0 : Credit.Original G a p) (e : G.Adj p x) : Extra G a x := by
  refine ⟨n,?_⟩
  by_cases m : x ∈ a.D
  · exact .inl m
  exact .inr (by_contra fun h => t.no g r
    (.inl ⟨⟨mem_compl.mpr m,n,p,p0,e.symm⟩,h⟩))

theorem Best.new (t : Best G a I v b) (g : Minimum G) (no : ¬ Alternative G)
    (out : p ∉ I) (r : p ∈ removable G b.H 3) (h : Belongs G b.X p) : New G a p := by
  obtain ⟨P,k,m⟩ := h
  have aa := t.reach.choose_spec.start_ready.focus.stable
  have group := (t.reach.agree.groups P).mpr k
  have bound := group.old_count g aa
  have s := t.reach.ready.focus.stable
  obtain ⟨Q,E,Z,u,eq,_,mv⟩ := t.reach.ready.marked g r k m
  have sub : E ⊆ P := by
    rw [eq]
    exact (u.sub.trans inter_subset_left).trans (Parts.self u.six)
  have enough : (P \ a.D).card < E.card := by
    by_cases d : degIn G b.H p = 3
    · have c := k.height g s r m d
      have := k.small g no c
      rcases u.allOr with z|z
      · omega
      have := z.2 (by rw [← eq]; exact (show Q ⊆ P from eq ▸ Parts.self u.six).trans c)
      omega
    have v : Credit.Stable G ((insert p b.D).erase p) b.X := by rw [Board.outside (b := b) r]; exact s
    have j := (u.full v g (by rw [Board.outside (b := b) r]; exact r)
      (by rw [Board.outside (b := b) r]; exact d)).2
    have := k.1.size g
    omega
  obtain ⟨z,zm,n⟩ := exists_mem_notMem_of_card_lt_card enough
  have o : Credit.Original G a z := ⟨by_contra fun l => n (mem_sdiff.mpr ⟨sub zm,l⟩),P,group,sub zm⟩
  refine ⟨⟨?_,P,group,m⟩,_,_,t.reach.choose_spec,(mem_removable.mp r).1⟩
  by_contra j
  exact ((mv _ zm).up t.reach (P := Credit.Original G a) (fun _ v => .inl v.2)
    (fun w => j w.1) o).not_ge (t.orig _ (t.reach.step (mv _ zm)) (t.stays (mv _ zm) out))

theorem support' (m : Mule G) (u : Three.Bare G) (t : Best G a I v b)
    (k : Credit.Group G b.X P) (s : S ⊆ P) (r : S ⊆ removable G b.H 3)
    (n : 2 ≤ S.card) : G.IsNClique 7 P ∧ S = P \ b.D := by
  have g := minimum_of_mule m
  have a := t.reach.ready.focus.stable
  have l : S ⊆ P \ b.D := fun _ h => mem_sdiff.mpr
    ⟨s h,mem_compl.mp (mem_removable.mp (r h)).1⟩
  have sz := k.old_count g a
  have c := (a.marks.nodes _ (k.trace g a.marks.nodes)).2.1
  have le := k.1.one g (show P ∩ b.D ⊆ P from inter_subset_left)
    (fun _ i _ j => c.isClique i j)
  have w : 4 ≤ ((P ∩ b.D) ∩ keys G P).card := by
    have := card_sdiff_add_card_inter (P ∩ b.D) (keys G P)
    rw [c.card_eq] at this
    omega
  have kl : 6 ≤ (keys G P).card := by
    have f : S ∪ ((P ∩ b.D) ∩ keys G P) ⊆ keys G P :=
      union_subset (fun _ i => (a.core g (r i) k (s i)).1) inter_subset_right
    have d : Disjoint S ((P ∩ b.D) ∩ keys G P) :=
      disjoint_left.mpr fun _ i j => (mem_sdiff.mp (l i)).2 (mem_inter.mp (mem_inter.mp j).1).2
    have := card_le_card f
    rw [card_union_of_disjoint d] at this
    omega
  have h : P ⊆ keys G P := by
    intro v i
    by_cases j : v ∈ keys G P
    · exact j
    obtain ⟨D,sD,nD⟩ := exists_subset_card_eq kl
    have q : G.IsNClique 7 (insert v D) :=
      (show G.IsNClique 6 D from ⟨fun _ h _ e => keys_clique G P _ (sD h) _ (sD e),nD⟩).insert
        (fun _ h => (mem_keys.mp (sD h)).2 v i (fun e => j (e.symm ▸ sD h)))
    by_contra bad
    have tip := k.1.two_tips i (fun h => bad (mem_keys.mpr ⟨i,h⟩))
    obtain ⟨z,x,ne⟩ := exists_mem_ne (show 1 < (P \ keys G P).card from tip) v
    obtain ⟨p,o⟩ := mem_sdiff.mp x
    have off : z ∉ insert v D := fun y => o (sD ((mem_insert.mp y).resolve_left ne))
    have lo := le_degIn_of_subset (G := G) (v := z) (subset_insert v D)
      (fun _ y => (mem_keys.mp (sD y)).2 z p (fun e => o (e.symm ▸ sD y)))
    have := Three.pure m u q z off
    omega
  have := k.small g (noalt g u) h
  have := card_le_card l
  exact ⟨⟨fun _ i _ j => keys_clique G P _ (h i) _ (h j),by omega⟩,eq_of_subset_of_card_le l (by omega)⟩

def Safe (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) (I : Finset V) (v : V) :=
  Base G a I v ∧ ∀ b, Best G a I v b → ∀ x ∈ removable G b.H 3, x ∉ I

theorem Best.mem (t : Best G a I v b) (g : Minimum G) (u : Three.Bare G)
    (o : Safe G a I v) (r : p ∈ removable G b.H 3) (h : Belongs G b.X p) : New G a p :=
  t.new g (noalt g u) (o.2 b t p r) r h

theorem Best.earliest (g : Minimum G) (u : Three.Bare G) (t : Best G a I v b) (o : Safe G a I v)
    (h : ∃ p ∈ removable G b.H 3, Belongs G b.X p) :
    ∃ P, Credit.Group G b.X P ∧ ∃ p ∈ P, p ∈ removable G b.H 3 ∧
      degIn G (removable G b.H 3 \ P) p ≤ 1 := by
  classical
  let R := removable G b.H 3
  let S := R.filter (Belongs G b.X)
  have new (p) (i : p ∈ S) := t.mem g u o (mem_filter.mp i).1 (mem_filter.mp i).2
  obtain ⟨x,r,m⟩ := h
  obtain ⟨p,i,_,_,L,e,d⟩ := first_in g new ⟨x,mem_filter.mpr ⟨r,m⟩⟩
  obtain ⟨rp,P,k,j⟩ := mem_filter.mp i
  have k₀ := (t.reach.agree.groups P).mpr k
  refine ⟨P,k,p,j,rp,?_⟩
  have f : Disjoint (anchors G (R \ P) p) L := by
    apply disjoint_left.mpr
    intro y w yl
    obtain ⟨o,a⟩ := mem_anchors.mp w
    obtain ⟨r,n⟩ := mem_sdiff.mp o
    by_cases q : Belongs G b.X y
    · exact disjoint_left.mp d (mem_erase.mpr ⟨a.ne.symm,mem_filter.mpr ⟨r,q⟩⟩) (e.sub yl)
    have y₀ := mt (t.reach.agree.groups.member y).mp q
    exact (t.extra g r y₀ e.start a).avoid e g a yl
  have v := e.bound g k₀ j f (sdiff_disjoint.mono_left (filter_subset ..))
  simpa [degIn,anchors,filter_filter] using v
theorem Best.pair (m : Mule G) (u : Three.Bare G) (t : Best G a I v b)
    (k : Credit.Group G b.X P) (j : p ∈ P) (r : p ∈ removable G b.H 3)
    (h : degIn G (removable G b.H 3 \ P) p ≤ 1) :
    G.IsNClique 7 P ∧ P \ b.D ⊆ removable G b.H 3 ∧ degIn G b.H p = 4 := by
  have g := minimum_of_mule m
  have a := t.reach.ready.focus.stable
  have z := a.split.1.degree g r
  change 3 ≤ degIn G b.H p ∧ degIn G b.H p ≤ 4 at z
  let R := removable G b.H 3
  have count : 2 ≤ degIn G R p ∧ (degIn G b.H p = 3 → 3 ≤ degIn G R p) := by
    by_cases d : degIn G b.H p = 4
    · exact ⟨rem_neighbors (a.split.1.not_three g) r d,by omega⟩
    have f : 3 ≤ degIn G R p := by
      refine z.1.trans (card_le_card ?_)
      intro y w
      obtain ⟨i,e⟩ := mem_anchors.mp w
      exact mem_anchors.mpr ⟨low_propagates (a.split.1.not_three g) r (by omega) i e,e⟩
    exact ⟨by omega,fun _ => f⟩
  have d := degIn_union (G := G) (v := p) (show Disjoint (R ∩ P) (R \ P) from
    disjoint_sdiff.mono_left inter_subset_right)
  rw [show R ∩ P ∪ (R \ P) = R by ext; simp] at d
  have pp : p ∈ R ∩ P := mem_inter.mpr ⟨r,j⟩
  have c := card_le_card (show anchors G (R ∩ P) p ⊆ (R ∩ P).erase p from
    fun _ w => mem_erase.mpr ⟨(mem_anchors.mp w).2.ne.symm,(mem_anchors.mp w).1⟩)
  rw [card_erase_of_mem pp] at c
  change degIn G (R ∩ P) p ≤ _ at c
  change degIn G (R \ P) p ≤ 1 at h
  obtain ⟨q,eq⟩ := support' m u t k (S := R ∩ P) inter_subset_right inter_subset_left (by omega)
  have sz := k.old_count g a
  rw [q.card_eq,← eq] at sz
  exact ⟨q,eq ▸ inter_subset_left,by
    by_contra v
    have := count.2 (by omega)
    omega⟩

def Sound (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) (I : Finset V) (v : V) :=
  Base G a I v ∧ ∀ b, Best G a I v b → ∃ Q, Credit.Clean G b.X b.H Q

theorem sound (m : Mule G) (u : Three.Bare G) (o : Safe G a I v)
    (hit : ∀ P, Credit.Group G a.X P → G.IsNClique 7 P → ¬ Disjoint I P) :
    Sound G a I v := by
  have g := minimum_of_mule m
  refine ⟨o.1,?_⟩
  intro b t
  by_cases h : ∃ p ∈ removable G b.H 3, Belongs G b.X p
  · obtain ⟨P,k,p,j,r,e⟩ := t.earliest g u o h
    obtain ⟨q,sub,_⟩ := t.pair m u k j r e
    obtain ⟨x,i,l⟩ := not_disjoint_iff.mp (hit P ((t.reach.agree.groups P).mpr k) q)
    exact (o.2 b t x (sub (mem_sdiff.mpr ⟨l,mem_compl.mp (t.sub i)⟩)) i).elim
  push Not at h
  have s := t.reach.ready.focus.stable
  have r := t.reach.ready.focus.rem
  have d : ∀ w ∈ removable G b.H 3, degIn G b.H w = 3 :=
    fun w h' => (s.low g h' (h _ h')).1
  obtain ⟨Q,i,_,c,l⟩ := tight_clique (k := 3) le_rfl (mem_removable.mp r).1
    (s.split.1.not_three g) (mem_removable.mp r).2 (d _ r)
    (fun _ hv hc => (d _ (mem_removable.mpr ⟨hv,hc⟩)).le)
  have q : Block G b.H Q := ⟨i,c,l⟩
  exact ⟨Q,q,fun _ hx => h _ (q.rem s.split.1 g hx)⟩

structure End (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V) (I : Finset V) (v : V) : Prop
    extends Best G a I v b where
  few : ∀ c, Best G a I v c → Reverse.count (Root G a) b.U ≤ Reverse.count (Root G a) c.U

theorem end_exists (r : Base G a I v) : ∃ b, End G a b I v := by
  classical
  obtain ⟨w,h⟩ := start r
  let S := univ.filter (Best G a I v)
  have p : w ∈ S := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨b,u,m⟩ := exists_min_image S (fun b => Reverse.count (Root G a) b.U) ⟨w,p⟩
  exact ⟨b,(mem_filter.mp u).2,fun c t => m c (mem_filter.mpr ⟨mem_univ _,t⟩)⟩

theorem End.decrease (l : End G a b I v) (t : Best G a I v c)
    (hz : z ∈ c.H) (h : b.U = c.H.erase z)
    (p : Root G a c.y) : Root G a z := by
  have cy := (mem_removable.mp t.reach.ready.focus.rem).1
  have k := l.few c t
  rw [h] at k
  change _ ≤ Reverse.count (Root G a) (c.H.erase c.y) at k
  have d := count_swap (Root G a) hz
  have e := count_swap (Root G a) (show c.y ∈ c.H from cy)
  by_contra o
  simp [p,o] at d e
  omega

theorem clear (g : Minimum G) (a₀ : Sound G a I v) (t : Best G a I v b) :
    ¬ Credit.Touch G a.X b.y ∧ ¬ Belongs G b.X b.y := by
  obtain ⟨Q,u⟩ := a₀.2 b t
  have h := u.toBlock.contains t.reach.ready.focus.rem
  exact ⟨mt (t.reach.agree.groups.touch _).mp
    (u.clear t.reach.ready.focus.stable g h),u.free _ h⟩

theorem End.origin (l : End G a b I v) (g : Minimum G) (f : Three.Bare G) (a₀ : Sound G a I v)
    {D : Finset V} (w : Credit.Play G b D) (menu : Range G b.J E) (sE : E ⊆ D)
    (h : z ∈ E) (u : ¬ Spent G a v z) : Root G a z := by
  obtain ⟨x,s⟩ := w.enter g (sE h)
  have y := (clear g a₀ l.toBest).1
  have fy : ¬ Credit.Fresh G a b.y := fun v => y v.2.2
  have t := l.toBest.keep s w.free fy u
  obtain ⟨Q,q⟩ := a₀.2 _ t
  have p := t.reach.ready.focus.use Q q
  obtain ⟨st,r,_,eq⟩ := w.arrival g (sE h)
  have zq := q.toBlock.contains r
  have ac := Credit.active q.toBlock st g q.free
  have tag := q.tag st g zq
  have lab := (w.release g (sE h) q p).1
  have pres : Credit.Present G b (roof G Q) :=
    ⟨Q.erase z,Credit.mem_tags.mpr (by rw [eq]; exact tag),lab⟩
  obtain ⟨T,ts,tl⟩ := (l.reach.agree.labels _).mpr pres
  by_contra no
  have outside : z ∉ T := fun v => no ⟨T,ts,v,_,tl⟩
  obtain ⟨w',vt,vp⟩ := regain f tl ac q.toBlock zq outside st.split g r menu h
  have step := (w.release g (sE h) q vp).2
  have k := l.toBest.keep step w.free fy u
  have old : Root G a w' := ⟨T,ts,vt,_,tl⟩
  exact no (l.decrease k (mem_removable.mp r).1 eq old)

theorem reference (t : Credit.Tag G a.X a.U T) (tx : x ∈ T)
    (hz : Root G a z ∨ Spent G a v z) (e : G.Adj x z)
    (g : Minimum G) (h : Base G a I v) : z ∈ T := by
  rcases hz with ⟨S,s,ys,_⟩|m
  · exact t.closed _ tx _ ((Credit.mem_tags.mp s).sub ys) e
  obtain ⟨r,_,u⟩ := info h m
  have yn : z ≠ a.y := by
    rintro rfl
    by_cases old : Credit.Tag G a.X a.H T
    · exact old.clear _ (old.closed x tx _ r e) u
    have q := t.complete h.ready.focus.rem h.ready.focus.stable g old
    exact q.clear h.ready.focus.stable g (mem_insert_self ..) u
  exact t.closed _ tx _ (mem_erase.mpr ⟨yn,r⟩) e

theorem impossible (m : Mule G) (u : Three.Bare G) (a₀ : Sound G a I v) : False := by
  classical
  have g := minimum_of_mule m
  obtain ⟨b,l⟩ := end_exists a₀.1
  obtain ⟨D,w⟩ := l.reach.ready.play g (clear g a₀ l.toBest).2
  obtain ⟨E,sE,h⟩ := narrow w.opt.menu
  let C := E.filter (Spent G a v)
  have paths : Paths G C := paths g a₀.1 ((w.alone g l.reach).mono ((filter_subset ..).trans sE))
    (fun _ hx => (mem_filter.mp hx).2)
  have cases' (y : V) (hv : y ∈ E) : Root G a y ∨ Spent G a v y :=
    or_iff_not_imp_right.mpr (l.origin g u a₀ w h sE hv)
  have get (x : V) (hx : x ∈ E) (n : x ∉ C) :
      ∃ T, G.IsNClique 3 T ∧ x ∈ T ∧ Disjoint T C ∧
        (∀ i ∈ T, ∀ j ∈ E, G.Adj i j → j ∈ T) ∧
        ∀ L ⊆ b.J, T ⊆ L → Settled G L T := by
    obtain ⟨T,t,xt,S,lab⟩ := (cases' _ hx).resolve_right (fun z => n (mem_filter.mpr ⟨hx,z⟩))
    have tag := Credit.mem_tags.mp t
    refine ⟨T,lab.three,xt,?_,fun i it v hv e => reference tag it (cases' _ hv) e g a₀.1,?_⟩
    · exact disjoint_left.mpr fun v i j => tag.clear v i (info a₀.1 (mem_filter.mp j).2).2.2
    intro L lj sub
    obtain ⟨W,hW,ll⟩ := (l.reach.agree.labels S).mp ⟨T,t,lab⟩
    have dj : Disjoint L W := by
      apply disjoint_left.mpr
      intro y hy hw
      have v : y ∈ b.H.erase b.y := (Credit.mem_tags.mp hW).sub hw
      rw [Board.opened (b := b) l.reach.ready.focus.rem] at v
      exact mem_compl.mp v (lj hy)
    exact ⟨S,W,lab,ll,dj,fun _ _ _ => size m u lab ll (dj.mono_left sub)⟩
  rcases h with ⟨L,s,p,rfl,_⟩|⟨Q,_,q,j,large⟩
  · have c : Cover G L C := by
      refine ⟨paths,filter_subset ..,?_⟩
      intro x i k
      obtain ⟨T,r,o,d,a,f⟩ := get x i k
      exact ⟨T,r,o,d,a,fun b => f L s (b.trans (fun _ h => (mem_highs.mp h).1))⟩
    exact noalt g u (c.alt m p)
  have cl : CliqueOn G E := fun _ i _ k => q.isClique (j i) (j k)
  obtain ⟨x,i,k⟩ := not_subset.mp (show ¬ E ⊆ C from
    fun s => paths.no_clique s (by omega) cl)
  obtain ⟨T,r,o,_,d,_⟩ := get x i k
  have sub : E ⊆ T := by
    intro y h
    by_cases n : x = y
    · exact n ▸ o
    exact d x o y h (cl _ i _ h n)
  have := card_le_card sub
  rw [r.card_eq] at this
  omega

theorem third (m : Mule G) (u : Three.Bare G) (o : Safe G a I v) :
    ∃ P, Credit.Group G a.X P ∧ G.IsNClique 7 P ∧ Disjoint I P := by
  by_contra! h
  exact impossible m u (sound m u o h)

end V5.B.Glade

end

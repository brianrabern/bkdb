import HighSeven.Triple
import HighSeven.Six

/-! ## Exchange.B.Briar -/

section
namespace V5.B.Briar

open Finset BK9 BK9.K6Free BK9.Reverse BK9.F BK9.F.Parts
open BK9.F.Credit

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b c : Board V} {P Q S T E L : Finset V} {p q x y z v : V} {i : ℕ}

theorem tip (g : Minimum G) (a₀ : Credit.Ready G a) (k : Credit.Group G a.X P)
    (n : ¬ P ⊆ keys G P) :
    ∃ x ∈ P, x ∈ a.H ∧ x ∉ removable G a.H 3 := by
  obtain ⟨v,j,t⟩ := not_subset.mp n
  have r := k.1.two_tips j (fun i => t (mem_keys.mpr ⟨j,i⟩))
  have s := a₀.focus.stable
  have c := (s.marks.nodes _ (k.trace g s.marks.nodes)).2.1
  have cap := k.1.one g (show P ∩ a.D ⊆ P from inter_subset_left) (fun _ a _ b => c.isClique a b)
  obtain ⟨y,v,off⟩ := exists_mem_notMem_of_card_lt_card (cap.trans_lt r)
  obtain ⟨ym,yk⟩ := mem_sdiff.mp v
  exact ⟨y,ym,mem_compl.mpr fun yd => off (mem_sdiff.mpr ⟨mem_inter.mpr ⟨ym,yd⟩,yk⟩),
    fun z => yk (s.core g z k ym).1⟩

theorem core (g : Minimum G) (a₀ : Credit.Ready G a) (k : Credit.Group G a.X P)
    (n : ¬ P ⊆ keys G P) (r : p ∈ removable G a.H 3) (j : p ∈ P) :
    ∃ x ∈ removable G a.H 3 \ P, G.Adj p x := by
  obtain ⟨w,m,h,z⟩ := tip g a₀ k n
  have d := k.old_count g a₀.focus.stable
  have := k.1.size g
  let R := removable G a.H 3
  have sub : insert w (R ∩ P) ⊆ P \ a.D := insert_subset (mem_sdiff.mpr ⟨m,mem_compl.mp h⟩)
    fun _ i => mem_sdiff.mpr ⟨(mem_inter.mp i).2,mem_compl.mp
      (mem_removable.mp (mem_inter.mp i).1).1⟩
  have f := card_le_card sub
  rw [card_insert_of_notMem (fun i => z (mem_inter.mp i).1)] at f
  have hh := a₀.focus.stable.split.1.degree g r
  have no : degIn G a.Dᶜ p ≠ 3 := fun e => n (k.height g a₀.focus.stable r j e)
  have lo := rem_neighbors (a₀.focus.stable.split.1.not_three g) r (show degIn G a.H p = 3+1 by
    unfold Board.H at *;omega)
  have t := card_le_card (show anchors G (R ∩ P) p ⊆ (R ∩ P).erase p from
    fun _ w => mem_erase_of_mem_anchors w)
  rw [card_erase_of_mem (mem_inter.mpr ⟨r,j⟩)] at t
  have eq := degIn_union (G := G) (v := p) (show Disjoint (R ∩ P) (R \ P) from
    disjoint_sdiff.mono_left inter_subset_right)
  rw [show R ∩ P ∪ (R \ P) = R by ext; simp] at eq
  change 2 ≤ degIn G R p at lo
  change degIn G (R ∩ P) p ≤ _ at t
  exact (degIn_pos_iff (G := G) (J := R \ P) (v := p)).mp (by omega)

theorem entry (g : Minimum G) (k : Credit.Group G a.X P) (j : p ∈ P)
    (e : Credit.Entry G a p i c L) (n : ¬ P ⊆ keys G P) (z : x ∉ P) (u : G.Adj p x)
    (d : ∀ W, Credit.Entry G a p i c W → x ∉ W) : False := by
  have s := e.walk.ready.focus.stable
  have f := (e.walk.agree.groups P).mp k
  obtain ⟨w,m,h,t⟩ := tip g e.walk.ready f n
  have aw : G.Adj p w := ((mem_keys.mp (s.core g e.rem f j).1).2 w m
    (fun l => t (l.symm ▸ e.rem))).symm
  obtain ⟨W,b,o⟩ := exists_crit _ (show ¬ ColOn G (c.H.erase w) 3 from
    fun l => t (mem_removable.mpr ⟨h,l⟩))
  have r : Credit.Entry G a p i c W := { e with sub := b.trans (erase_subset ..), crit := o }
  have cap := (degIn_le_degree (G := G) (insert w (insert x W) ∪ (P ∩ c.D)) p).trans (g.degree_le p)
  have dis : Disjoint (insert w (insert x W)) (P ∩ c.D) := by
    refine disjoint_insert_left.mpr ⟨fun i => mem_compl.mp h (mem_inter.mp i).2,
      disjoint_insert_left.mpr ⟨fun i => z (mem_inter.mp i).1,?_⟩⟩
    exact disjoint_compl_left.mono r.sub inter_subset_right
  have no : w ∉ insert x W := fun i => (mem_insert.mp i).elim (fun e => z (e ▸ m))
    (fun j => (mem_erase.mp (b j)).1 rfl)
  rw [degIn_union dis,f.five g s r.rem j,degIn_insert_of_notMem no,ite_eq_left aw,
    degIn_insert_of_notMem (d W r),ite_eq_left u] at cap
  have := r.min_deg
  omega

theorem earliest (g : Minimum G) (w : Credit.Reaches G a b)
    (orig : ∀ p ∈ removable G b.H 3, Belongs G b.X p → New G a p)
    (extra : ∀ p ∈ removable G b.H 3, ¬ Belongs G a.X p →
      ∀ q, Credit.Original G a q → G.Adj q p → Extra G a p)
    (h : ∃ p ∈ removable G b.H 3, Belongs G b.X p) :
    ∃ P, Credit.Group G b.X P ∧ P ⊆ keys G P ∧ ∃ p ∈ P, p ∈ removable G b.H 3 ∧
      degIn G (removable G b.H 3 \ P) p ≤ 1 := by
  classical
  let R := removable G b.H 3
  let S := R.filter (Belongs G b.X)
  have new (p) (i : p ∈ S) := orig p (mem_filter.mp i).1 (mem_filter.mp i).2
  obtain ⟨x,r,m⟩ := h
  obtain ⟨p,i,t,c,L,e,d⟩ := first_in g new ⟨x,mem_filter.mpr ⟨r,m⟩⟩
  obtain ⟨rp,P,k,j⟩ := mem_filter.mp i
  have k₀ := (w.agree.groups P).mpr k
  have off (y) (u : y ∈ R \ P) (a' : G.Adj p y) (W) (e : Credit.Entry G a p t c W) :
      y ∉ W := by
    obtain ⟨r,n⟩ := mem_sdiff.mp u
    by_cases q : Belongs G b.X y
    · exact fun yl => disjoint_left.mp d
        (mem_erase.mpr ⟨a'.ne.symm,mem_filter.mpr ⟨r,q⟩⟩) (e.sub yl)
    have y₀ := mt (w.agree.groups.member y).mp q
    exact (extra y r y₀ p e.start a').avoid e g a'
  refine ⟨P,k,?_,p,j,rp,?_⟩
  · by_contra n
    obtain ⟨v,f,u⟩ := core g w.ready k n rp j
    exact entry g k₀ j e n (mem_sdiff.mp f).2 u (off v f u)
  have f : Disjoint (anchors G (R \ P) p) L := disjoint_left.mpr
    fun _ h => off _ (mem_anchors.mp h).1 (mem_anchors.mp h).2 L e
  have v := e.bound g k₀ j f (sdiff_disjoint.mono_left (filter_subset ..))
  simpa [degIn,anchors,filter_filter] using v

theorem limit (k : Credit.Group G X P) (g : Minimum G) (no : G.CliqueFree 8)
    (c : P ⊆ keys G P) : P.card ≤ 7 := by
  have := k.1.size g
  by_contra! n
  exact no P ⟨fun _ i _ j => keys_clique G P _ (c i) _ (c j),by omega⟩

theorem orig (t : Credit.Displaced G a b) (g : Minimum G) (no : G.CliqueFree 8)
    (r : p ∈ removable G b.H 3) (h : Belongs G b.X p) : New G a p := by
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
      have := limit k g no c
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
    (fun w => j w.1) o).not_ge (t.orig _ (t.reach.step (mv _ zm)))

theorem pair (g : Minimum G) (u : G.CliqueFree 8) (a₀ : Credit.Ready G b)
    (k : Credit.Group G b.X P) (f : P ⊆ keys G P) (j : p ∈ P) (r : p ∈ removable G b.H 3)
    (h : degIn G (removable G b.H 3 \ P) p ≤ 1) :
    G.IsNClique 7 P ∧ P \ b.D ⊆ removable G b.H 3 ∧ degIn G b.H p = 4 := by
  have a := a₀.focus.stable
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
  have sz := k.old_count g a
  have sub : R ∩ P ⊆ P \ b.D := fun _ i => mem_sdiff.mpr
    ⟨(mem_inter.mp i).2,mem_compl.mp (mem_removable.mp (mem_inter.mp i).1).1⟩
  have le := card_le_card sub
  have := limit k g u f
  have eq := eq_of_subset_of_card_le sub (by omega)
  have q : G.IsNClique 7 P := ⟨fun _ i _ j => keys_clique G P _ (f i) _ (f j),by omega⟩
  rw [q.card_eq,← eq] at sz
  exact ⟨q,eq ▸ inter_subset_left,by
    by_contra v
    have := count.2 (by omega)
    omega⟩

theorem high (g : Minimum G) (u : G.CliqueFree 8) (t : Credit.Top G a b)
    (k : Credit.Group G b.X P) (j : p ∈ P) (r : p ∈ removable G b.H 3) :
    G.degree p ≠ 8 := by
  intro dp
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
  have w := orig t.toDisplaced g u r ⟨_,k,j⟩
  obtain ⟨_,c,L,e⟩ := w.enter g
  have ka := (t.reach.agree.groups P).mpr k
  have kc := (e.walk.agree.groups P).mp ka
  have cover : anchors G b.H p \ P ⊆ a.D := by
    intro x i
    obtain ⟨o,xp⟩ := mem_sdiff.mp i
    by_cases b₀ : Belongs G b.X x
    · exact (orig t.toDisplaced g u (l x o) b₀).1.1
    have f := (mem_anchors.mp o).2
    have no := (t.extra g (l _ o) (mt (t.reach.agree.groups.member x).mp b₀) w.1 f).avoid e g f
    have lo := e.min_deg
    have z := kc.five g e.walk.ready.focus.stable e.rem j
    have dis : Disjoint (P ∩ c.D) L := disjoint_compl_right.mono inter_subset_right e.sub
    have g₀ := degIn_le_degree (G := G) (insert x (P ∩ c.D ∪ L)) p
    rw [degIn_insert_of_notMem (by simp [xp,no]),ite_eq_left f,degIn_union dis,dp] at g₀
    omega
  have ksmall := limit k g u (k.height g s r j n)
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

theorem snag (g : Minimum G) (u : G.CliqueFree 8) (t : Credit.Top G a b)
    (h : ∃ p ∈ removable G b.H 3, Belongs G b.X p) :
    ∃ P p, Thicket.Snag G a b P p := by
  obtain ⟨P,k,f,p,j,r,c⟩ := earliest g t.reach (fun _ => orig t.toDisplaced g u)
    (fun _ r n _ => t.extra g r n) h
  obtain ⟨q,both,d⟩ := pair g u t.reach.ready k f j r c
  refine ⟨P,p,k,q,both,j,r,d,c,?_⟩
  intro v hv dv
  have vd : v ∈ b.D := by_contra fun n =>
    high g u t k hv (both (mem_sdiff.mpr ⟨hv,n⟩)) dv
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
  have top := t.move st (orig t.toDisplaced g u r ⟨P,k,j⟩).1 ⟨va,P,(t.reach.agree.groups P).mpr k,hv⟩
  exact high g u top ((st.agree.groups P).mp k) hv st.toH dv

theorem clean (g : Minimum G) (u : G.CliqueFree 8) (t : Credit.Top G a b) :
    (∃ P p, Thicket.Snag G a b P p) ∨ ∃ Q, Credit.Clean G b.X b.H Q := by
  by_cases h : ∃ p ∈ removable G b.H 3, Belongs G b.X p
  · exact .inl (snag g u t h)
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

theorem pure (g : Minimum G) (h : Piece G P) (k : G.IsNClique 7 P) :
    F.Pure G P := by
  intro x n
  by_contra! many
  have d : (P \ anchors G P x).card ≤ 1 := by
    apply card_le_one.mpr
    intro i f j m
    obtain ⟨iv,in'⟩ := mem_sdiff.mp f
    obtain ⟨jv,jn⟩ := mem_sdiff.mp m
    exact two_misses g k n many iv jv (fun e => in' (mem_anchors.mpr ⟨iv,e⟩))
      (fun e => jn (mem_anchors.mpr ⟨jv,e⟩))
  have u := card_sdiff_add_card_eq_card (show anchors G P x ⊆ P from filter_subset ..)
  rw [k.card_eq] at u
  obtain ⟨Q,s,f⟩ := exists_subset_card_eq (show 6 ≤ (anchors G P x).card by omega)
  have sub : Q ⊆ P := s.trans (filter_subset ..)
  have c : G.IsNClique 6 Q := ⟨fun _ i _ j => k.isClique (sub i) (sub j),f⟩
  obtain ⟨v,i⟩ := card_pos.mp (show 0 < Q.card by omega)
  apply n
  rw [← h.six_eq g c (fun d => disjoint_left.mp d i (sub i))]
  apply inside c
  have := le_degIn_of_subset (G := G) (v := x) (Subset.refl Q) (fun _ j => (mem_anchors.mp (s j)).2)
  omega

theorem split (g : Minimum G) (u : G.CliqueFree 8) (r : Credit.Ready G a) :
    Thicket.Regular G a ∨ ∃ b P p, Credit.Top G a b ∧ Thicket.Snag G a b P p ∧ F.Pure G P := by
  by_cases h : ∀ b, Credit.Top G a b → ∃ Q, Credit.Clean G b.X b.H Q
  · exact .inl ⟨r,h⟩
  push Not at h
  obtain ⟨b,t,no⟩ := h
  obtain ⟨P,p,s⟩ := (clean g u t).resolve_right (by simpa using no)
  exact .inr ⟨b,P,p,t,s,pure g s.group.1 s.seven⟩

end V5.B.Briar

end

/-! ## Exchange.B.Willow -/

section
namespace V5.B.Willow

open Finset BK9 BK9.K6Free BK9.Reverse BK9.F BK9.F.Parts
open BK9.F.Credit

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b c : Board V} {J W A D P Q S T E L : Finset V} {p q x y z v w : V} {i : ℕ}

omit [Fintype V] in
theorem pair (h : ColOn G J 3) (m : W ⊆ J) (k : G.IsNClique 3 W)
    (closed : ∀ u ∈ W, ∀ v ∈ J, G.Adj u v → v ∈ W) (i : w ∈ W)
    (xn : x ∉ J) (yn : y ∉ J) (no : ¬ G.Adj x y)
    (dx : degIn G (J \ W) x ≤ 1) (dy : degIn G (J \ W) y ≤ 1) :
    ColOn G ((insert x (insert y J)).erase w) 3 := by
  obtain ⟨c,l,t⟩ := h
  let E := anchors G (J \ W) x ∪ anchors G (J \ W) y
  obtain ⟨d,q,r⟩ := exists_mem_notMem_of_card_lt_card
    (show (E.image c).card < (range 3).card by
      rw [card_range];exact card_image_le.trans_lt ((card_union_le ..).trans_lt
        ((Nat.add_le_add dx dy).trans_lt (by decide))))
  let σ := Equiv.swap (c w) d
  let f (v) := if v ∈ W then σ (c v) else if v ∈ J then c v else d
  have dw := mem_range.mp q
  have ev (v) (n : v ∈ (insert x (insert y J)).erase w) (u : v ∉ J) :
      v = x ∨ v = y := by simp [u] at n;tauto
  have miss (v) (n : v ∈ (insert x (insert y J)).erase w) (j : v ∈ J)
      (u) (k' : u ∈ (insert x (insert y J)).erase w) (o : u ∉ J) (e : G.Adj u v) :
      f u ≠ f v := by
    have t' : u ∉ W := fun p => o (m p)
    simp only [f,ite_eq_right t',ite_eq_right o,ite_eq_left j]
    split
    · exact fun eq => (mem_erase.mp n).1 (by_contra fun ne =>
        t v j w (m i) (k.isClique ‹_› i ne) (σ.injective
          (eq.symm.trans (Equiv.swap_apply_left _ _).symm)))
    intro eq
    apply r
    refine mem_image.mpr ⟨v,?_,eq.symm⟩
    have v' := mem_anchors.mpr ⟨mem_sdiff.mpr ⟨j,by assumption⟩,e⟩
    rcases ev _ k' o with rfl|rfl
    · exact mem_union_left _ v'
    exact mem_union_right _ v'
  refine ⟨f,?_,?_⟩
  · intro v hv
    unfold f
    split
    · have := l w (m i)
      have := l v (m ‹_›)
      unfold σ
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    split
    · exact l v ‹_›
    exact dw
  intro u n v o e
  by_cases a : u ∈ J
  · by_cases b : v ∈ J
    · simp only [f,ite_eq_left a,ite_eq_left b]
      split <;> split
      · exact σ.injective.ne (t u a v b e)
      · exact (‹v ∉ W› (closed _ ‹_› _ b e)).elim
      · exact (‹u ∉ W› (closed _ ‹_› _ a e.symm)).elim
      exact t u a v b e
    exact (miss _ n a _ o b e.symm).symm
  by_cases b : v ∈ J
  · exact miss _ o b _ n a e
  have hn := ev _ n a
  have ho := ev _ o b
  rcases hn with rfl|rfl <;> rcases ho with rfl|rfl <;>
    first | exact (e.ne rfl).elim | exact (no e).elim | exact (no e.symm).elim

theorem compress (g : Minimum G) (r : Credit.Ready G b)
    (t : Credit.Tag G b.X b.U W) (h : x ∈ removable G b.J 5) (yJ : y ∈ b.J)
    (ne : x ≠ y) (no : ¬ G.Adj x y) (ax : ∀ v ∈ W, G.Adj x v) (ay : ∀ v ∈ W, G.Adj y v)
    (dx : 5 ≤ degIn G b.J x) (dy : 5 ≤ degIn G b.J y) : False := by
  have f := r.focus
  have j : b.U = b.Jᶜ := Board.opened (b := b) f.rem
  have xJ := (mem_removable.mp h).1
  have bound (z) (d : 5 ≤ degIn G b.J z) (e : ∀ v ∈ W, G.Adj z v) :
      degIn G (b.U \ W) z ≤ 1 := by
    have p := (degIn_le_degree (G := G) (b.J ∪ b.U) z).trans (g.degree_le z)
    rw [degIn_union (show Disjoint b.J b.U by rw [j]; exact disjoint_compl_right)] at p
    have h := degIn_union (G := G) (sdiff_disjoint (s := W) (t := b.U)) z
    rw [sdiff_union_of_subset t.sub] at h
    have l := le_degIn_of_subset (G := G) (v := z) (Subset.refl W) e
    rw [t.three.card_eq] at l
    omega
  obtain ⟨w,i⟩ := card_pos.mp (show 0 < W.card by rw [t.three.card_eq];decide)
  let D := (b.J.erase x).erase y
  have eq : Dᶜ = insert x (insert y b.U) := by
    rw [j]; ext v; simp [D];tauto
  have l := pair (show ColOn G b.U 3 from (mem_removable.mp f.rem).2) t.sub t.three
    t.closed i (by rw [j]; simp [xJ] : x ∉ b.U) (by rw [j]; simp [yJ] : y ∉ b.U)
    no (bound _ dx ax) (bound _ dy ay)
  have ok : Split G D := ⟨(mem_removable.mp h).2.mono (erase_subset ..),w,
    mem_removable.mpr (by rw [eq]; exact ⟨by simp [t.sub i],l⟩)⟩
  have m := f.stable.split.2 D ok
  have p := card_erase_add_one (mem_erase.mpr ⟨ne.symm,yJ⟩ : y ∈ b.J.erase x)
  have d : b.J.card = b.D.card + 1 := card_insert_of_notMem
    (mem_compl.mp (mem_removable.mp f.rem).1)
  have u := card_erase_add_one xJ
  unfold D at m
  omega

theorem settle (g : Minimum G) (u : G.CliqueFree 8) (r : Credit.Ready G b)
    (l : Label G T S) (o : Label G W S) (t : Credit.Tag G b.X b.U W)
    (sl : L ⊆ b.J) (d : ∀ v ∈ L, 5 ≤ degIn G L v)
    (lift : removable G L 5 ⊆ removable G b.J 5) (s : T ⊆ highs G L) :
    Settled G L T := by
  have jl : Disjoint b.J W := by
    have sub := t.sub
    rw [show b.U = b.Jᶜ from Board.opened (b := b) r.focus.rem] at sub
    exact disjoint_compl_right.mono_right sub
  have dj := jl.mono_left sl
  have sub : T ⊆ L := fun _ i => (mem_highs.mp (s i)).1
  have dis := dj.mono_left sub
  refine ⟨S,W,l,o,dj,?_⟩
  intro x h e
  let K := T ∪ W
  have k : K ⊆ S := union_subset l.sub o.sub
  have all (x) (i : x ∈ S) (v) (j : v ∈ K) (n : x ≠ v) : G.Adj x v :=
    (mem_union.mp j).elim (fun a => l.universal a i n) (fun a => o.universal a i n)
  have q : G.IsNClique 6 K :=
    ⟨fun x i => all x (k i),by rw [show K = T ∪ W from rfl,card_union_of_disjoint dis,
      l.three.card_eq,o.three.card_eq]⟩
  have xk : x ∉ K := fun i => (mem_union.mp i).elim (fun j => (e _ j).ne rfl)
    (disjoint_left.mp dj (mem_removable.mp h).1)
  by_contra! big
  have xs := l.common (by omega) e
  have xa (v) (j : v ∈ K) := all x xs v j (fun eq => xk (eq.symm ▸ j))
  have c := q.insert xa
  obtain ⟨y,ys,yo⟩ := exists_mem_notMem_of_card_lt_card (show (insert x K).card < S.card by
    rw [c.card_eq];omega)
  obtain ⟨ne,yk⟩ := not_or.mp (mt mem_insert.mpr yo)
  have ya (v) (j : v ∈ K) := all y ys v j (fun eq => yk (eq.symm ▸ j))
  have miss : ¬ G.Adj x y := by
    intro p
    exact u _ (c.insert (a := y) fun v m => (mem_insert.mp m).elim (fun e => e.symm ▸ p.symm) (ya v))
  have yl : y ∈ L := by
    by_contra n
    obtain ⟨v,i⟩ := card_pos.mp (show 0 < T.card by rw [l.three.card_eq]; decide)
    have a := (degIn_le_degree (G := G) (insert y (L ∪ W)) v).trans (g.degree_le v)
    have w : y ∉ W := fun j => yk (mem_union_right _ j)
    rw [degIn_insert_of_notMem (by simp [n,w]),ite_eq_left (ya v (mem_union_left _ i)).symm,
      degIn_union dj,(mem_highs.mp (s i)).2.2] at a
    have z := le_degIn_of_subset (G := G) (v := v) (Subset.refl W) fun p j =>
      o.universal j (l.sub i) (fun e => disjoint_left.mp dis (e ▸ i) j)
    rw [o.three.card_eq] at z
    omega
  exact compress g r t (lift h) (sl yl) (Ne.symm ne) miss
    (fun _ j => xa _ (mem_union_right _ j)) (fun _ j => ya _ (mem_union_right _ j))
    ((d _ (mem_removable.mp h).1).trans (degIn_mono sl x)) ((d _ yl).trans (degIn_mono sl y))

omit [Fintype V] in
theorem trim (p : Projected G J) :
    ∃ L ⊆ J, Projected G L ∧ highs G L ⊆ highs G J ∧ removable G L 5 ⊆ removable G J 5 ∧ ∀ v ∈ L, 5 ≤ degIn G L v := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases h : ∀ v ∈ J, 5 ≤ degIn G J v
    · exact ⟨J,Subset.rfl,p,Subset.rfl,Subset.rfl,h⟩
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
    obtain ⟨L,s,q,h,vv,t⟩ := ih (J.erase v) (erase_ssubset i)
      ⟨bad,⟨x,r'⟩,fun _ k => (degIn_mono (erase_subset ..) _).trans (p.deg _ (lifts _ k)),
        fun _ k => p.free _ (k.trans (erase_subset ..))⟩
    refine ⟨L,s.trans (erase_subset ..),q,h.trans ?_,(fun _ h => lifts _ (vv h)),t⟩
    intro w k
    obtain ⟨a,b,d⟩ := mem_highs.mp k
    have r := lifts w (mem_removable.mpr ⟨a,b⟩)
    exact mem_highs.mpr ⟨(mem_removable.mp r).1,(mem_removable.mp r).2,
      le_antisymm (p.deg _ r) (d ▸ degIn_mono (erase_subset v J) w)⟩

def Range (G : SimpleGraph V) [DecidableRel G.Adj] (J E : Finset V) : Prop :=
  (∃ L ⊆ J, Projected G L ∧ E = highs G L ∧ removable G L 5 ⊆ removable G J 5 ∧ ∀ w ∈ L, 5 ≤ degIn G L w ∧ degIn G J w ≤ 6) ∨
  ∃ K ⊆ J, G.IsNClique 6 K ∧ E ⊆ K ∧ 4 ≤ E.card

omit [Fintype V] in
theorem narrow (m : Credit.Menu G J y E) : ∃ T ⊆ E, Range G J T := by
  rcases m with ⟨Z,s,i,p,rfl⟩|⟨Q,k,q,t,_,l⟩
  · obtain ⟨L,u,a,h,r,d⟩ := trim p
    exact ⟨_,h,Or.inl ⟨_,u.trans sdiff_subset,a,rfl,(by rw [i.rem s.bad s.cap];exact r),fun w i => ⟨d _ i,s.cap _ (sdiff_subset (u i))⟩⟩⟩
  exact ⟨E,Subset.rfl,Or.inr ⟨_,k,q,t,l⟩⟩

theorem regain (u : ¬ F.Alternative G) (a : Label G T (roof G Q)) (b : Active G Q)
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
    fun d => u (disjoint_return g a b d))
  refine ⟨p,tp,pq,.inl (fun w v => ?_)⟩
  have ne : z ≠ p := fun h => outside (h.symm ▸ tp)
  rcases menu with ⟨L,k,_,rfl,_,d⟩|⟨L,s,c,t,_⟩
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

open V5.B.Orchard V5.B.Thicket
theorem origin (l : Final G a b) (g : Minimum G) (f : ¬ F.Alternative G) (a₀ : Regular G a)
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

theorem impossible (m : Mule G) (u : ¬ F.Alternative G) (a₀ : Regular G a) : False := by
  classical
  have g := minimum_of_mule m
  obtain ⟨b,l⟩ := final_exists a₀.1
  obtain ⟨D,w⟩ := l.reach.ready.play g (clear g a₀ l.toTop).2
  obtain ⟨E,sE,h⟩ := narrow w.opt.menu
  let C := E.filter (Credit.Charged G a)
  have paths : Paths G C := ((w.alone g l.reach).mono ((filter_subset ..).trans sE)).paths g
    (fun _ hx => (mem_filter.mp hx).2)
  have cases' (v : V) (hv : v ∈ E) : Root G a v ∨ Credit.Charged G a v :=
    or_iff_not_imp_right.mpr (origin l g u a₀ w h sE hv)
  have get (x : V) (hx : x ∈ E) (n : x ∉ C) :
      ∃ T, G.IsNClique 3 T ∧ x ∈ T ∧ Disjoint T C ∧
        (∀ i ∈ T, ∀ j ∈ E, G.Adj i j → j ∈ T) ∧
        ∀ L ⊆ b.J, (∀ z ∈ L, 5 ≤ degIn G L z) → removable G L 5 ⊆ removable G b.J 5 →
          T ⊆ highs G L → Settled G L T := by
    obtain ⟨T,t,xt,S,lab⟩ := (cases' _ hx).resolve_right (fun z => n (mem_filter.mpr ⟨hx,z⟩))
    have tag := Credit.mem_tags.mp t
    refine ⟨T,lab.three,xt,?_,fun i it v hv e => reference tag it (cases' _ hv) e g a₀.1,?_⟩
    · exact disjoint_left.mpr fun v i j => tag.clear v i (mem_filter.mp j).2.1.touch
    intro L lj low lift sub
    obtain ⟨W,hW,ll⟩ := (l.reach.agree.labels S).mp ⟨T,t,lab⟩
    exact settle g (fun _ h => u (.inl ⟨_,h⟩)) l.reach.ready lab ll (Credit.mem_tags.mp hW)
      lj low lift sub
  rcases h with ⟨L,s,p,rfl,lift,low⟩|⟨Q,_,q,j,large⟩
  · have c : Cover G L C := by
      refine ⟨paths,filter_subset ..,?_⟩
      intro x i k
      obtain ⟨T,r,o,d,a,f⟩ := get x i k
      exact ⟨T,r,o,d,a,f L s (fun _ k => (low _ k).1) lift⟩
    exact u (c.alt m p)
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

theorem next (m : Mule G) (u : ¬ F.Alternative G) (r : Credit.Ready G a) :
    ∃ b P p, Credit.Top G a b ∧ Thicket.Snag G a b P p ∧ F.Pure G P :=
  (Briar.split (minimum_of_mule m) (fun _ h => u (.inl ⟨_,h⟩)) r).resolve_left (impossible m u)

end V5.B.Willow

end

/-! ## Exchange.B.Bough -/

section
namespace V5.B.Bough

open Finset BK9 BK9.K6Free BK9.Reverse BK9.F BK9.F.Parts
open BK9.F.Credit V5.B.Thicket V5.B.Orchard

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b c d : Board V} {i j : ℕ} {I R P Q S T E L : Finset V} {p q x y z v w : V}

def Point (G : SimpleGraph V) (a : Board V) (x : V) :=
  x ∈ a.H ∧ ¬ Belongs G a.X x ∧ Credit.Touch G a.X x

structure Dawn (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V)
    (T : Finset V) (i : ℕ) (b : Board V) : Prop where
  walk : Credit.Walk G a i b
  prior : ∀ j c, Credit.Walk G a j c → ∀ x ∈ T, x ∈ removable G c.H 3 → i ≤ j
  old : ∀ x ∈ T, Point G a x
  hits : ∃ x ∈ T, x ∈ removable G b.H 3

theorem departed (w : Credit.Walk G a i b) (init : Point G a x) (n : x ∉ b.H) :
    ∃ j c, Credit.Walk G a j c ∧ x ∈ removable G c.H 3 := by
  induction w with
  | start => exact (n init.1).elim
  | @next _ b c y z w s ih =>
    by_cases e : x = y
    · exact ⟨_,_,w,e ▸ s.fromH⟩
    exact ih (fun h => n (w.old s (.inr init.2.2) h e))

theorem dawn_exists (w : Credit.Walk G a i b) (s : ∀ x ∈ T, Point G a x)
    (xT : x ∈ T) (n : x ∉ b.H) : ∃ k d, Dawn G a T k d := by
  classical
  let P := fun k => ∃ d, Credit.Walk G a k d ∧ ∃ v ∈ T, v ∈ removable G d.H 3
  obtain ⟨j,c,u,r⟩ := departed w (s _ xT) n
  have ex : ∃ k, P k := ⟨j,c,u,x,xT,r⟩
  obtain ⟨d,t,h⟩ := Nat.find_spec ex
  exact ⟨_,d,t,fun j c l v p m => Nat.find_min' ex ⟨c,l,v,p,m⟩,s,h⟩

theorem Dawn.advance (k : Dawn G a T i b) (g : Minimum G)
    (u : Credit.Walk G a j c) (l : j < i) (s : Credit.Step G c d y z) (sub : T ⊆ c.H) :
    T ⊆ d.H ∧ ∀ x ∈ T, ∀ v, ¬ Belongs G a.X v → G.Adj x v →
      (v ∈ c.H → v ∈ d.H) ∧ (j+1 < i → v ∈ d.H → v ∈ c.H) := by
  have off (x) (xt : x ∈ T) : x ∈ c.H.erase y := mem_erase.mpr
    ⟨fun e => l.not_ge (k.prior _ _ u x xt (e ▸ s.fromH)),sub xt⟩
  have keep (x) (xt : x ∈ T) : x ∈ d.H.erase z :=
    (u.same s (.inr (k.old x xt).2.2)).mp (off _ xt)
  refine ⟨fun _ m => (mem_erase.mp (keep _ m)).2,fun x xt v n e => ?_⟩
  have t := s.near x (off _ xt) (keep _ xt) ((u.agree.groups.touch x).mp (k.old _ xt).2.2) v e
  constructor
  · intro h
    have ne : v ≠ y := fun eq => l.not_ge
      (k.prior _ _ u x xt (u.follows g (eq ▸ s.fromH) n (sub xt) e))
    exact (mem_erase.mp (t.mp (mem_erase.mpr ⟨ne,h⟩))).2
  intro l' h
  have w := u.next s
  have ne : v ≠ z := fun eq => l'.not_ge (k.prior _ _ w x xt
    (w.follows g (eq ▸ s.toH) n (mem_erase.mp (keep _ xt)).2 e))
  exact (mem_erase.mp (t.mpr (mem_erase.mpr ⟨ne,h⟩))).2

theorem Dawn.quiet (k : Dawn G a T i b) (g : Minimum G)
    (u : Credit.Walk G a j c) (l : j < i) : Credit.Quiet G a c T := by
  induction u with
  | start => exact ⟨fun _ h => (k.old _ h).1,fun _ _ _ _ _ => Iff.rfl⟩
  | @next n c d y z u s ih =>
    obtain ⟨sub,stay⟩ := ih (by omega)
    obtain ⟨p,q⟩ := k.advance g u (by omega) s sub
    exact ⟨p,fun x h v m e => (stay x h v m e).trans ⟨(q x h v m e).1,(q x h v m e).2 l⟩⟩

theorem Dawn.intact (k : Dawn G a T i b) (g : Minimum G) :
    T ⊆ b.H ∧ ∀ x ∈ T, ∀ v ∈ a.H, ¬ Belongs G a.X v → G.Adj x v → v ∈ b.H := by
  have w := k.walk
  cases w with
  | start => exact ⟨fun _ h => (k.old _ h).1,fun _ _ _ h _ _ => h⟩
  | @next n c d y z u s =>
    obtain ⟨sub,stay⟩ := k.quiet g u (by omega)
    obtain ⟨p,q⟩ := k.advance g u (by omega) s sub
    exact ⟨p,fun x h v hv m e => (q x h v m e).1 ((stay x h v m e).mp hv)⟩
theorem firstAlone (u : Alone G a T) (r : ∀ x ∈ T, Point G a x)
    (m : x ∈ T) (n : y ∈ T) (e : G.Adj x y) :
    ∃ i b, Dawn G a T i b := by
  obtain ⟨_,w,_,t⟩ := u x m
  exact dawn_exists w.choose_spec r n
    (fun h => mem_compl.mp h (t (mem_erase.mpr ⟨e.ne.symm,n⟩)))

theorem linked (w : Credit.Walk G a i b) (g : Minimum G) (v : Point G a x)
    (r : x ∈ removable G b.H 3) (k : Belongs G a.X p) (e : G.Adj x p) :
    p ∈ removable G b.H 3 :=
  w.ready.focus.stable.contacts g r (mt (w.agree.groups.member x).mpr v.2.1)
    ((w.agree.groups.member p).mp k) e

theorem small (w : Credit.Walk G a i b) (g : Minimum G) (v : Point G a x)
    (r : x ∈ removable G b.H 3) : degIn G b.H x = 3 :=
  (w.ready.focus.stable.low g r (mt (w.agree.groups.member x).mpr v.2.1)).1

theorem degreeT (u : Alone G a T) (g : Minimum G) (h : ∀ x ∈ T, Point G a x)
    (m : x ∈ T) : degIn G T x ≤ 2 := by
  by_contra! hi
  let S := insert x (anchors G T x)
  have sub : S ⊆ T := insert_subset m (filter_subset ..)
  have xm : x ∈ S := mem_insert_self ..
  obtain ⟨y,n,e⟩ := degIn_pos_iff.mp (show 0 < degIn G T x by omega)
  obtain ⟨i,c,k⟩ := firstAlone (u.mono sub) (fun _ j => h _ (sub j)) xm
    (mem_insert_of_mem (mem_anchors.mpr ⟨n,e⟩)) e
  have all := (k.intact g).1
  obtain ⟨v,t,r⟩ := k.hits
  have z : x ∈ removable G c.H 3 := by
    rcases mem_insert.mp t with rfl|l
    · exact r
    exact k.walk.follows g r (h _ (sub t)).2.1 (all xm) (mem_anchors.mp l).2
  obtain ⟨p,o,f⟩ := (h _ m).2.2
  have b := (mem_removable.mp (linked k.walk g (h _ m) z o f)).1
  have l : insert p (anchors G T x) ⊆ anchors G c.H x := by
    intro v t
    rcases mem_insert.mp t with rfl|s
    · exact mem_anchors.mpr ⟨b,f⟩
    exact mem_anchors.mpr ⟨all (mem_insert_of_mem s),(mem_anchors.mp s).2⟩
  have j := (card_le_card l).trans (small k.walk g (h _ m) z).le
  rw [card_insert_of_notMem (fun t => (h _ (mem_anchors.mp t).1).2.1 o)] at j
  unfold degIn at hi
  omega

theorem boundT (u : Alone G a T) (g : Minimum G) (h : ∀ x ∈ T, Point G a x)
    (m : x ∈ T) (k : Belongs G a.X p) (e : G.Adj x p) : degIn G T p ≤ 2 := by
  obtain ⟨b,w,r,t⟩ := u x m
  have j := linked w.choose_spec g (h _ m) r k e
  have s := w.ready.focus.stable
  obtain ⟨P,q,v⟩ := k
  have f := ((w.agree.groups P).mp q).five g s j v
  have d : Disjoint (P ∩ b.D) (T.erase x) := disjoint_left.mpr fun _ a i =>
    (h _ (mem_erase.mp i).2).2.1 ⟨_,q,(mem_inter.mp a).1⟩
  have hi := degIn_mono (G := G) (union_subset (inter_subset_right (s₁ := P)) t) p
  rw [degIn_union d,f] at hi
  have bound := (degIn_le_degree (G := G) (b.D ∪ b.H) p).trans (g.degree_le _)
  rw [degIn_union (show Disjoint b.D b.H from disjoint_compl_right)] at bound
  have lo := s.split.1.degree g j
  have eq := degIn_insert_of_notMem (G := G) (x := p) (notMem_erase x T)
  rw [insert_erase m,ite_eq_left e.symm] at eq
  unfold Board.H at bound
  omega
structure Loop (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V)
    (T : Finset V) : Prop where
  ref : ∀ x ∈ T, Point G a x
  alone : Alone G a T
  nonempty : T.Nonempty
  degree : ∀ x ∈ T, 2 ≤ degIn G T x
  span : ∀ S ⊆ T, S.Nonempty → (∀ x ∈ S, ∀ y ∈ T, G.Adj x y → y ∈ S) → T ⊆ S

theorem loop_exists (u : Alone G a T) (r : ∀ x ∈ T, Point G a x) (n : T.Nonempty)
    (d : ∀ x ∈ T, 2 ≤ degIn G T x) : ∃ S ⊆ T, Loop G a S := by
  classical
  let F := T.powerset.filter fun S => S.Nonempty ∧ ∀ x ∈ S, 2 ≤ degIn G S x
  obtain ⟨S,k,l⟩ := exists_min_image F Finset.card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,n,d⟩⟩
  obtain ⟨s,h,b⟩ := mem_filter.mp k
  replace s := mem_powerset.mp s
  refine ⟨S,s,fun _ m => r _ (s m),u.mono s,h,b,?_⟩
  intro W t e c
  have g (x) (m : x ∈ W) : 2 ≤ degIn G W x := by
    refine (b _ (t m)).trans (card_le_card ?_)
    intro y j
    obtain ⟨p,q⟩ := mem_anchors.mp j
    exact mem_anchors.mpr ⟨c _ m _ p q,q⟩
  exact (eq_of_subset_of_card_le t (l W (mem_filter.mpr ⟨mem_powerset.mpr (t.trans s),e,g⟩))).symm.subset

theorem Loop.first (t : Loop G a T) : ∃ i b, Dawn G a T i b := by
  obtain ⟨x,m⟩ := t.nonempty
  obtain ⟨y,n,e⟩ := degIn_pos_iff.mp (show 0 < degIn G T x by have := t.degree _ m;omega)
  exact firstAlone t.alone t.ref m n e

theorem Loop.twice (t : Loop G a T) (g : Minimum G) (m : x ∈ T) :
    degIn G T x = 2 := le_antisymm (degreeT t.alone g t.ref m) (t.degree _ m)

theorem Loop.spread (t : Loop G a T) (g : Minimum G) (w : Credit.Walk G a i b) (s : T ⊆ b.H)
    (j : x ∈ T) (r : x ∈ removable G b.H 3) : T ⊆ removable G b.H 3 := by
  have k : T ⊆ T ∩ removable G b.H 3 := by
    apply t.span _ inter_subset_left ⟨x,mem_inter.mpr ⟨j,r⟩⟩
    intro v vm u um e
    obtain ⟨p,q⟩ := mem_inter.mp vm
    exact mem_inter.mpr ⟨um,w.follows g q (t.ref _ p).2.1 (s um) e.symm⟩
  exact k.trans inter_subset_right

theorem Loop.all (t : Loop G a T) (g : Minimum G) (k : Dawn G a T i b) :
    T ⊆ removable G b.H 3 := by
  obtain ⟨x,h,r⟩ := k.hits
  exact t.spread g k.walk (k.intact g).1 h r

theorem Loop.anchor_set (t : Loop G a T) (g : Minimum G) (k : Dawn G a T i b)
    (m : x ∈ T) (o : Belongs G a.X p) (e : G.Adj x p) :
    anchors G b.H x = insert p (anchors G T x) := by
  have r := t.all g k m
  have f := linked k.walk g (t.ref _ m) r o e
  have s : insert p (anchors G T x) ⊆ anchors G b.H x := insert_subset (mem_anchors.mpr ⟨(mem_removable.mp f).1,e⟩)
    (filter_subset_filter (G.Adj x) (k.intact g).1)
  symm
  apply eq_of_subset_of_card_le s
  have n : p ∉ anchors G T x := fun h => (t.ref _ (mem_anchors.mp h).1).2.1 o
  rw [card_insert_of_notMem n]
  exact (small k.walk g (t.ref _ m) r).le.trans (Nat.succ_le_succ (t.degree _ m))

theorem Loop.only (t : Loop G a T) (g : Minimum G) (m : x ∈ T)
    (o : Belongs G a.X p) (e : G.Adj x p) (h : Belongs G a.X q) (f : G.Adj x q) : q = p := by
  obtain ⟨i,b,k⟩ := t.first
  have d := linked k.walk g (t.ref _ m) (t.all g k m) h f
  have v := mem_anchors.mpr ⟨(mem_removable.mp d).1,f⟩
  rw [t.anchor_set g k m o e] at v
  exact (mem_insert.mp v).resolve_right fun j => (t.ref _ (mem_anchors.mp j).1).2.1 h

theorem Loop.limit (t : Loop G a T) (g : Minimum G) (m : x ∈ T)
    (o : Belongs G a.X p) (e : G.Adj x p) :
    anchors G a.H x ⊆ insert p (anchors G T x) := by
  obtain ⟨i,b,k⟩ := t.first
  intro v j
  obtain ⟨h,f⟩ := mem_anchors.mp j
  by_cases u : Belongs G a.X v
  · exact mem_insert.mpr (.inl (t.only g m o e u f))
  rw [← t.anchor_set g k m o e]
  exact mem_anchors.mpr ⟨(k.intact g).2 x m v h u f,f⟩

theorem Loop.closed (t : Loop G a T) (g : Minimum G) (s : L ⊆ a.H)
    (l : Crit G 3 L) (m : x ∈ T) (n : x ∈ L) (o : Belongs G a.X p) (e : G.Adj x p) :
    insert p (anchors G T x) ⊆ L := by
  have h := (filter_subset_filter (G.Adj x) s).trans (t.limit g m o e)
  have eq := eq_of_subset_of_card_le h
    ((card_insert_le ..).trans ((Nat.succ_le_succ (t.twice g m).le).trans (l.le_degIn n)))
  rw [← eq]
  exact filter_subset ..

structure Base (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V)
    (I : Finset V) (v : V) : Prop where
  ready : Credit.Ready G a
  sub : I ⊆ a.H
  grp : ∀ p ∈ I, Belongs G a.X p
  rem : v ∈ removable G a.H 3
  mark : Belongs G a.X v
  four : degIn G a.H v = 4
  cost : degIn G (removable G a.H 3) v ≤ 2

def Spent (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) (v x : V) : Prop :=
  Credit.Charged G a x ∨ G.Adj x v ∧ x ∈ a.H ∧ ¬ Belongs G a.X x

theorem info (d : Base G a I v) (h : Spent G a v x) :
    x ∈ a.H ∧ ¬ Belongs G a.X x ∧ Credit.Touch G a.X x :=
  h.elim (fun m => ⟨m.1.1,m.1.2.1,m.1.touch⟩) (fun m =>
    ⟨m.2.1,m.2.2,_,d.mark,m.1⟩)

theorem Base.in_core (d : Base G a I v) (e : G.Adj x v) (m : x ∈ a.H) :
    ∃ L ⊆ a.H, Crit G 3 L ∧ x ∈ L := by
  let U := anchors G (removable G a.H 3) v
  have t : U.card ≤ 2 := d.cost
  obtain ⟨w,i,h⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert x U).card < (anchors G a.H v).card from
      (card_insert_le ..).trans_lt (by change U.card + 1 < degIn G a.H v;rw [d.four];omega))
  obtain ⟨wH,f⟩ := mem_anchors.mp i
  obtain ⟨ne,o⟩ := not_or.mp (mt mem_insert.mpr h)
  have n : ¬ ColOn G (a.H.erase w) 3 := fun c => o
    (mem_anchors.mpr ⟨mem_removable.mpr ⟨wH,c⟩,f⟩)
  obtain ⟨L,s,l⟩ := exists_crit _ n
  have y : v ∈ L := by
    by_contra no
    exact l.1 ((mem_removable.mp d.rem).2.mono fun u i =>
      mem_erase.mpr ⟨fun eq => no (eq ▸ i),(mem_erase.mp (s i)).2⟩)
  refine ⟨L,s.trans (erase_subset ..),l,?_⟩
  by_contra bad
  have sub : insert w (insert x (anchors G L v)) ⊆ anchors G a.H v :=
    insert_subset i (insert_subset (mem_anchors.mpr ⟨m,e.symm⟩)
      (filter_subset_filter (G.Adj v) (s.trans (erase_subset ..))))
  have b := (card_le_card sub).trans d.four.le
  rw [card_insert_of_notMem (fun i => (mem_insert.mp i).elim ne
    (fun h => (mem_erase.mp (s (mem_anchors.mp h).1)).1 rfl)),
    card_insert_of_notMem (fun h => bad (mem_anchors.mp h).1)] at b
  have k := l.le_degIn y
  unfold degIn at k
  omega

theorem paths (g : Minimum G) (d : Base G a I v) (l : Alone G a T)
    (h : ∀ x ∈ T, Spent G a v x) : Paths G T := by
  classical
  have point : ∀ x ∈ T, Point G a x := fun x i => info d (h x i)
  refine ⟨fun _ m => degreeT l g point m,?_⟩
  intro S s n
  by_contra! no
  obtain ⟨W,u,t⟩ := loop_exists (l.mono s) (fun _ h => point _ (s h)) n no
  by_cases all : ∀ x ∈ W, Credit.Charged G a x
  · obtain ⟨x,j,b⟩ := (t.alone.paths g all).2 W Subset.rfl t.nonempty
    have := t.degree x j
    omega
  push Not at all
  obtain ⟨x,m,r⟩ := all
  obtain ⟨e,i,_⟩ := (h x (s (u m))).resolve_left r
  obtain ⟨L,k,c,z⟩ := d.in_core e i
  have sub : W ⊆ W ∩ L := by
    apply t.span _ inter_subset_left ⟨x,mem_inter.mpr ⟨m,z⟩⟩
    intro y j p o f
    obtain ⟨b,n⟩ := mem_inter.mp j
    obtain ⟨q,a',b'⟩ := (t.ref y b).2.2
    exact mem_inter.mpr ⟨o,t.closed g k c b n a' b' (mem_insert_of_mem (mem_anchors.mpr ⟨o,f⟩))⟩
  have inc : W ⊆ anchors G W v := by
    intro y j
    rcases h y (s (u j)) with ⟨⟨_,_,p,o,f⟩,_⟩|⟨f,_⟩
    · exact (mem_compl.mp (k (t.closed g k c j (mem_inter.mp (sub j)).2 o.2 f
        (mem_insert_self ..))) o.1).elim
    exact mem_anchors.mpr ⟨j,f.symm⟩
  have z := (card_le_card inc).trans (boundT t.alone g t.ref m d.mark e)
  have hi := (t.degree x m).trans (card_le_card (show anchors G W x ⊆ W.erase x from
    fun _ h => mem_erase_of_mem_anchors h))
  rw [card_erase_of_mem m] at hi
  omega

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

def Safe (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) (I : Finset V) (v : V) :=
  Base G a I v ∧ ∀ b, Best G a I v b → ∀ x ∈ removable G b.H 3, x ∉ I

def Sound (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) (I : Finset V) (v : V) :=
  Base G a I v ∧ ∀ b, Best G a I v b → ∃ Q, Credit.Clean G b.X b.H Q

theorem sound (m : Mule G) (u : ¬ F.Alternative G) (o : Safe G a I v)
    (hit : ∀ P, Credit.Group G a.X P → G.IsNClique 7 P → ¬ Disjoint I P) :
    Sound G a I v := by
  have g := minimum_of_mule m
  refine ⟨o.1,?_⟩
  intro b t
  by_cases h : ∃ p ∈ removable G b.H 3, Belongs G b.X p
  · obtain ⟨P,k,f,p,j,r,e⟩ := Briar.earliest g t.reach
      (fun x r => t.new g u (o.2 _ t x r) r) (fun _ r n _ => t.extra g r n) h
    obtain ⟨q,sub,_⟩ := Briar.pair g (fun _ h => u (.inl ⟨_,h⟩)) t.reach.ready k f j r e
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

theorem End.origin (l : End G a b I v) (g : Minimum G) (f : ¬ F.Alternative G) (a₀ : Sound G a I v)
    {D : Finset V} (w : Credit.Play G b D) (menu : Willow.Range G b.J E) (sE : E ⊆ D)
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
  obtain ⟨w',vt,vp⟩ := Willow.regain f tl ac q.toBlock zq outside st.split g r menu h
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

theorem impossible (m : Mule G) (u : ¬ F.Alternative G) (a₀ : Sound G a I v) : False := by
  classical
  have g := minimum_of_mule m
  obtain ⟨b,l⟩ := end_exists a₀.1
  obtain ⟨D,w⟩ := l.reach.ready.play g (clear g a₀ l.toBest).2
  obtain ⟨E,sE,h⟩ := Willow.narrow w.opt.menu
  let C := E.filter (Spent G a v)
  have paths : Paths G C := paths g a₀.1 ((w.alone g l.reach).mono ((filter_subset ..).trans sE))
    (fun _ hx => (mem_filter.mp hx).2)
  have cases' (y : V) (hv : y ∈ E) : Root G a y ∨ Spent G a v y :=
    or_iff_not_imp_right.mpr (l.origin g u a₀ w h sE hv)
  have get (x : V) (hx : x ∈ E) (n : x ∉ C) :
      ∃ T, G.IsNClique 3 T ∧ x ∈ T ∧ Disjoint T C ∧
        (∀ i ∈ T, ∀ j ∈ E, G.Adj i j → j ∈ T) ∧
        ∀ L ⊆ b.J, (∀ z ∈ L, 5 ≤ degIn G L z) → removable G L 5 ⊆ removable G b.J 5 →
          T ⊆ highs G L → Settled G L T := by
    obtain ⟨T,t,xt,S,lab⟩ := (cases' _ hx).resolve_right (fun z => n (mem_filter.mpr ⟨hx,z⟩))
    have tag := Credit.mem_tags.mp t
    refine ⟨T,lab.three,xt,?_,fun i it v hv e => reference tag it (cases' _ hv) e g a₀.1,?_⟩
    · exact disjoint_left.mpr fun v i j => tag.clear v i (info a₀.1 (mem_filter.mp j).2).2.2
    intro L lj low lift sub
    obtain ⟨W,hW,ll⟩ := (l.reach.agree.labels S).mp ⟨T,t,lab⟩
    exact Willow.settle g (fun _ h => u (.inl ⟨_,h⟩)) l.reach.ready lab ll (Credit.mem_tags.mp hW)
      lj low lift sub
  rcases h with ⟨L,s,p,rfl,lift,low⟩|⟨Q,_,q,j,large⟩
  · have c : Cover G L C := by
      refine ⟨paths,filter_subset ..,?_⟩
      intro x i k
      obtain ⟨T,r,o,d,a,f⟩ := get x i k
      exact ⟨T,r,o,d,a,f L s (fun _ k => (low _ k).1) lift⟩
    exact u (c.alt m p)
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

theorem third (m : Mule G) (u : ¬ F.Alternative G) (o : Safe G a I v) :
    ∃ P, Credit.Group G a.X P ∧ G.IsNClique 7 P ∧ Disjoint I P := by
  by_contra! h
  exact impossible m u (sound m u o h)

theorem soundLow (m : Mule G) (u : ¬ F.Alternative G) (o : Glade.Safe G a I v)
    (hit : ∀ P, Credit.Group G a.X P → G.IsNClique 7 P → ¬ Disjoint I P) :
    Glade.Sound G a I v := by
  have g := minimum_of_mule m
  refine ⟨o.1,?_⟩
  intro b t
  by_cases h : ∃ p ∈ removable G b.H 3, Belongs G b.X p
  · obtain ⟨P,k,f,p,j,r,e⟩ := Briar.earliest g t.reach
      (fun x r => t.new g u (o.2 _ t x r) r) (fun _ r n _ => t.extra g r n) h
    obtain ⟨q,sub,_⟩ := Briar.pair g (fun _ h => u (.inl ⟨_,h⟩)) t.reach.ready k f j r e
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

theorem originLow (l : Glade.End G a b I v) (g : Minimum G) (f : ¬ F.Alternative G) (a₀ : Glade.Sound G a I v)
    {D : Finset V} (w : Credit.Play G b D) (menu : Willow.Range G b.J E) (sE : E ⊆ D)
    (h : z ∈ E) (u : ¬ Glade.Spent G a v z) : Root G a z := by
  obtain ⟨x,s⟩ := w.enter g (sE h)
  have y := (Glade.clear g a₀ l.toBest).1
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
  obtain ⟨w',vt,vp⟩ := Willow.regain f tl ac q.toBlock zq outside st.split g r menu h
  have step := (w.release g (sE h) q vp).2
  have k := l.toBest.keep step w.free fy u
  have old : Root G a w' := ⟨T,ts,vt,_,tl⟩
  exact no (l.decrease k (mem_removable.mp r).1 eq old)

theorem impossibleLow (m : Mule G) (u : ¬ F.Alternative G) (a₀ : Glade.Sound G a I v) : False := by
  classical
  have g := minimum_of_mule m
  obtain ⟨b,l⟩ := Glade.end_exists a₀.1
  obtain ⟨D,w⟩ := l.reach.ready.play g (Glade.clear g a₀ l.toBest).2
  obtain ⟨E,sE,h⟩ := Willow.narrow w.opt.menu
  let C := E.filter (Glade.Spent G a v)
  have paths : Paths G C := Glade.paths g a₀.1 ((w.alone g l.reach).mono ((filter_subset ..).trans sE))
    (fun _ hx => (mem_filter.mp hx).2)
  have cases' (y : V) (hv : y ∈ E) : Root G a y ∨ Glade.Spent G a v y :=
    or_iff_not_imp_right.mpr (originLow l g u a₀ w h sE hv)
  have get (x : V) (hx : x ∈ E) (n : x ∉ C) :
      ∃ T, G.IsNClique 3 T ∧ x ∈ T ∧ Disjoint T C ∧
        (∀ i ∈ T, ∀ j ∈ E, G.Adj i j → j ∈ T) ∧
        ∀ L ⊆ b.J, (∀ z ∈ L, 5 ≤ degIn G L z) → removable G L 5 ⊆ removable G b.J 5 →
          T ⊆ highs G L → Settled G L T := by
    obtain ⟨T,t,xt,S,lab⟩ := (cases' _ hx).resolve_right (fun z => n (mem_filter.mpr ⟨hx,z⟩))
    have tag := Credit.mem_tags.mp t
    refine ⟨T,lab.three,xt,?_,fun i it v hv e => Glade.reference tag it (cases' _ hv) e g a₀.1,?_⟩
    · exact disjoint_left.mpr fun v i j => tag.clear v i (Glade.info a₀.1 (mem_filter.mp j).2).2.2
    intro L lj low lift sub
    obtain ⟨W,hW,ll⟩ := (l.reach.agree.labels S).mp ⟨T,t,lab⟩
    exact Willow.settle g (fun _ h => u (.inl ⟨_,h⟩)) l.reach.ready lab ll (Credit.mem_tags.mp hW)
      lj low lift sub
  rcases h with ⟨L,s,p,rfl,lift,low⟩|⟨Q,_,q,j,large⟩
  · have c : Cover G L C := by
      refine ⟨paths,filter_subset ..,?_⟩
      intro x i k
      obtain ⟨T,r,o,d,a,f⟩ := get x i k
      exact ⟨T,r,o,d,a,f L s (fun _ k => (low _ k).1) lift⟩
    exact u (c.alt m p)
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

theorem thirdLow (m : Mule G) (u : ¬ F.Alternative G) (o : Glade.Safe G a I v) :
    ∃ P, Credit.Group G a.X P ∧ G.IsNClique 7 P ∧ Disjoint I P := by
  by_contra! h
  exact impossibleLow m u (soundLow m u o h)

theorem safeLow (h : Triple.Pair G a P Q x y) (m : Mule G) (u : ¬ F.Alternative G) :
    ∃ z, Glade.Safe G a {x,y} z := by
  have g := minimum_of_mule m
  have sz := F.outer h.lp h.xp
  obtain ⟨z,i,n⟩ := exists_mem_ne (show 1 < (anchors G (univ \ P) x).card by
    unfold degIn at sz;have := h.dx;omega) y
  obtain ⟨o,e⟩ := mem_anchors.mp i
  have zp := (mem_sdiff.mp o).2
  have f := m.low_adj h.dx h.dy (fun n => disjoint_left.mp h.dis (n ▸ h.xp) h.yq)
  have bx : Belongs G a.X x := ⟨_,h.left,h.xp⟩
  have by' : Belongs G a.X y := ⟨_,h.right,h.yq⟩
  have rz := Triple.force g h.ready h.left h.xp h.dx h.rx e zp
  refine ⟨z,⟨h.ready,insert_subset (mem_removable.mp h.rx).1
    (singleton_subset_iff.mpr (mem_removable.mp h.ry).1),?_,rz,⟨_,bx,e.symm⟩⟩,?_⟩
  · intro w j
    simp only [mem_insert,mem_singleton] at j
    rcases j with rfl|rfl <;> assumption
  intro b t w r k
  have rb : x ∈ removable G b.H 3 := by
    simp only [mem_insert,mem_singleton] at k
    rcases k with rfl|rfl
    · exact r
    exact Triple.force g t.reach.ready ((t.reach.agree.groups Q).mp h.right)
      h.yq h.dy r f.symm (disjoint_left.mp h.dis h.xp)
  have r' := Triple.force g t.reach.ready ((t.reach.agree.groups P).mp h.left) h.xp h.dx rb e zp
  by_cases a' : Belongs G a.X z
  · have z' : z ∉ ({x,y} : Finset V) := by simp [e.ne.symm,n]
    exact mem_compl.mp (mem_removable.mp rz).1
      (t.new g u z' r' ((t.reach.agree.groups.member _).mp a')).1.1
  exact t.no g r' (.inr ⟨rfl,a'⟩)

theorem last (h : Triple.Pair G a P Q x y) (m : Mule G) (u : ¬ F.Alternative G) :
    ∃ R z, Credit.Group G a.X R ∧ G.IsNClique 7 R ∧ Disjoint P R ∧ Disjoint Q R ∧
      z ∈ R ∧ G.degree z = 8 ∧ z ∈ removable G a.H 3 := by
  obtain ⟨v,d⟩ := safeLow h m u
  obtain ⟨R,k,r,i⟩ := thirdLow m u d
  have g := minimum_of_mule m
  have xr := disjoint_left.mp i (mem_insert_self ..)
  have yr := disjoint_left.mp i (mem_insert_of_mem (mem_singleton_self _))
  have pr := F.pure_disjoint g h.lp (Briar.pure g h.left.1 h.lp) r (fun e => xr (e ▸ h.xp))
  have qr := F.pure_disjoint g h.rq (Briar.pure g h.right.1 h.rq) r (fun e => yr (e ▸ h.yq))
  obtain ⟨z,j,dz⟩ := F.low_of_pure g u r (Briar.pure g k.1 r)
  exact ⟨R,z,k,r,pr,qr,j,dz,Triple.force g h.ready h.left h.xp h.dx h.rx
    (m.low_adj h.dx dz (fun e => xr (e.symm ▸ j))) (disjoint_right.mp pr j)⟩

theorem init (m : Mule G) (u : ¬ F.Alternative G) :
    ∃ a b c P Q R x y z p, Credit.Ready G b ∧ Snag G a b P p ∧
      Credit.Step G b c p x ∧ Triple.Triangle G c P Q R x y z := by
  have g := minimum_of_mule m
  obtain ⟨a,r⟩ := Credit.ready_exists g
  obtain ⟨b,P,p,t,s,fP⟩ := Willow.next m u r
  obtain ⟨c,Q,q,l,h,fQ⟩ := Willow.next m u t.reach.ready
  obtain ⟨x,i,d⟩ := F.low_of_pure g u s.seven fP
  obtain ⟨y,j,f⟩ := F.low_of_pure g u h.seven fQ
  have ne : P ≠ Q := fun e => mem_compl.mp (h.old x (e ▸ i) d).1 (s.old x i d).2
  have z := F.pure_disjoint g s.seven fP h.seven ne
  obtain ⟨w,o⟩ := Triple.reach g t.reach.ready s i d
  have k := (o.agree.groups P).mp s.group
  have e := m.low_adj d f (fun h => disjoint_left.mp z (h ▸ i) j)
  have pair : Triple.Pair G w P Q x y :=
    ⟨o.target,k,(o.agree.groups Q).mp ((l.reach.agree.groups Q).mpr h.group),
      s.seven,h.seven,z,i,j,d,f,o.toH,Triple.force g o.target k i d o.toH e (disjoint_right.mp z j)⟩
  obtain ⟨R,v,a',b',c',d',i',f',r'⟩ := last pair m u
  exact ⟨a,b,w,P,Q,R,x,y,v,p,t.reach.ready,s,o,pair,a',b',c',d',i',f',r'⟩

theorem only (t : Triple.Triangle G a P Q R x y z) (m : Mule G) (u : ¬ F.Alternative G)
    (piece : Piece G S) (k : G.IsNClique 7 S) : S = P ∨ S = Q ∨ S = R := by
  obtain ⟨v,i,f⟩ := F.low_of_pure (minimum_of_mule m) u k (Briar.pure (minimum_of_mule m) piece k)
  have yx := disjoint_right.mp t.dis t.yq
  have zx := disjoint_right.mp t.pr t.zr
  have n : y ≠ z := fun e => disjoint_left.mp t.qr (e ▸ t.yq) t.zr
  have e := Barrier.ends t.lp t.xp t.dx yx zx
    (m.low_adj t.dx t.dy (fun e => yx (e ▸ t.xp)))
    (m.low_adj t.dx t.dz (fun e => zx (e ▸ t.xp))) n
  have p : v ∈ P ∨ v = y ∨ v = z := by
    by_cases l : v ∈ P
    · exact .inl l
    have o : v ∈ anchors G (univ \ P) x := mem_anchors.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,l⟩,m.low_adj t.dx f (fun d => l (d ▸ t.xp))⟩
    rw [e,mem_insert,mem_singleton] at o
    exact .inr o
  have eq (W) (j : v ∈ W) (q : G.IsNClique 7 W) : S = W :=
    by_contra fun ne => disjoint_left.mp (F.pure_disjoint (minimum_of_mule m) k
      (Briar.pure (minimum_of_mule m) piece k) q ne) i j
  exact p.imp (fun h => eq _ h t.lp)
    (fun h => h.imp (fun (r : v = y) => eq _ (r.symm ▸ t.yq) t.rq) (fun (r : v = z) => eq _ (r.symm ▸ t.zr) t.seven))

theorem charge (g : Minimum G) (r : Credit.Ready G a) (s : Snag G c a P p) :
    degIn G (removable G a.H 3) p ≤ 2 := by
  let M := removable G a.H 3
  have d := degIn_union (G := G) (v := p) (show Disjoint (M ∩ P) (M \ P) from
    disjoint_sdiff.mono_left inter_subset_right)
  rw [show M ∩ P ∪ (M \ P) = M by ext; simp] at d
  have k := s.group.old_count g r.focus.stable
  rw [s.seven.card_eq] at k
  have le := card_le_card (show anchors G (M ∩ P) p ⊆ (P \ a.D).erase p from by
    intro v h
    obtain ⟨i,e⟩ := mem_anchors.mp h
    obtain ⟨m,j⟩ := mem_inter.mp i
    exact mem_erase.mpr ⟨e.ne.symm,mem_sdiff.mpr ⟨j,mem_compl.mp (mem_removable.mp m).1⟩⟩)
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨s.here,mem_compl.mp (mem_removable.mp s.rem).1⟩)] at le
  change degIn G (M ∩ P) p ≤ _ at le
  have cost : degIn G (M \ P) p ≤ 1 := s.cost
  change degIn G M p ≤ 2
  omega

theorem Best.block (t : Best G a I p b) (g : Minimum G) (u : ¬ F.Alternative G)
    (s : Snag G c a P p) (away : ∀ v ∈ I, G.Adj p v → v ∈ P) :
    p ∉ removable G b.H 3 := by
  intro r
  have stable := t.reach.ready.focus.stable
  have k := (t.reach.agree.groups P).mp s.group
  have z := stable.split.1.degree g r
  change 3 ≤ degIn G b.H p ∧ degIn G b.H p ≤ 4 at z
  have lo : 2 ≤ degIn G (removable G b.H 3) p := by
    by_cases d : degIn G b.H p = 4
    · exact rem_neighbors (stable.split.1.not_three g) r d
    refine le_trans (show 2 ≤ degIn G b.H p by omega) (card_le_card ?_)
    intro v j
    obtain ⟨h,e⟩ := mem_anchors.mp j
    exact mem_anchors.mpr ⟨low_propagates (stable.split.1.not_three g) r (by omega) h e,e⟩
  have sz := k.old_count g stable
  rw [s.seven.card_eq] at sz
  obtain ⟨v,i,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ((P \ b.D).erase p).card < (anchors G (removable G b.H 3) p).card by
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨s.here,mem_compl.mp (mem_removable.mp r).1⟩)]
      exact lt_of_lt_of_le (by omega) lo)
  obtain ⟨w,e⟩ := mem_anchors.mp i
  have o : v ∉ P := fun j => n (mem_erase.mpr ⟨e.ne.symm,mem_sdiff.mpr
    ⟨j,mem_compl.mp (mem_removable.mp w).1⟩⟩)
  have here : v ∈ a.H := by
    have d := s.group.five g t.base.ready.focus.stable s.rem s.here
    have f := Orbit.degree G a.D p
    change degIn G a.D p + degIn G a.H p = _ at f
    apply mem_compl.mpr
    intro vD
    have v := degIn_mono (G := G) (insert_subset vD (inter_subset_right (s₁ := P))) p
    rw [degIn_insert_of_notMem (by simp [o]),ite_eq_left e] at v
    have := s.four
    have := g.degree_le p
    omega
  by_cases q : Belongs G b.X v
  · exact mem_compl.mp here (t.new g u (fun j => o (away v j e)) w q).1.1
  exact t.no g w (.inr ⟨e.symm,here,mt (t.reach.agree.groups.member _).mp q⟩)

theorem alternative (m : Mule G) : F.Alternative G := by
  by_contra u
  obtain ⟨c,a,b,P,Q,R,x,y,z,p,r,s,h,t⟩ := init m u
  have g := minimum_of_mule m
  have yq := (h.agree.groups Q).mpr t.right
  have zr := (h.agree.groups R).mpr t.last
  have py := disjoint_left.mp t.dis s.here
  have pz := disjoint_left.mp t.pr s.here
  have xy := disjoint_left.mp t.dis t.xp
  have xz := disjoint_left.mp t.pr t.xp
  have np : p ≠ x := fun e => mem_compl.mp (mem_removable.mp s.rem).1
    (e.symm ▸ (s.old x t.xp t.dx).2)
  have ny : p ≠ y := fun e => py (e.symm ▸ t.yq)
  have nz : p ≠ z := fun e => pz (e.symm ▸ t.zr)
  have axy := m.low_adj t.dx t.dy (fun e => xy (e.symm ▸ t.yq))
  have axz := m.low_adj t.dx t.dz (fun e => xz (e.symm ▸ t.zr))
  have ayz := m.low_adj t.dy t.dz (fun e => disjoint_left.mp t.qr (e ▸ t.yq) t.zr)
  have by' : Belongs G a.X y := ⟨Q,yq,t.yq⟩
  have bz : Belongs G a.X z := ⟨R,zr,t.zr⟩
  have bp : Belongs G a.X p := ⟨P,s.group,s.here⟩
  have yh : y ∈ a.H := (mem_erase.mp ((h.same y (.inl by')).mpr
    (mem_erase.mpr ⟨axy.ne.symm,(mem_removable.mp t.ry).1⟩))).2
  have zh : z ∈ a.H := (mem_erase.mp ((h.same z (.inl bz)).mpr
    (mem_erase.mpr ⟨axz.ne.symm,(mem_removable.mp t.rz).1⟩))).2
  let I : Finset V := {p,y,z}
  have base : Base G a I p := by
    refine ⟨r,insert_subset (mem_removable.mp s.rem).1
      (insert_subset yh (singleton_subset_iff.mpr zh)),?_,s.rem,bp,s.four,charge g r s⟩
    intro w i
    simp only [I,mem_insert,mem_singleton] at i
    rcases i with rfl|rfl|rfl <;> assumption
  have away : ∀ v ∈ I, G.Adj p v → v ∈ P := by
    intro v i e
    simp only [I,mem_insert,mem_singleton] at i
    rcases i with eq|eq|eq <;> subst v
    · exact (e.ne rfl).elim
    · have b := Barrier.ends t.rq t.yq t.dy xy (disjoint_right.mp t.qr t.zr)
        axy.symm ayz axz.ne
      have i : p ∈ anchors G (univ \ Q) y := mem_anchors.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ _,py⟩,e.symm⟩
      simp [b,np,nz] at i
    have b := Barrier.ends t.seven t.zr t.dz xz (disjoint_left.mp t.qr t.yq)
      axz.symm ayz.symm axy.ne
    have i : p ∈ anchors G (univ \ R) z := mem_anchors.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,pz⟩,e.symm⟩
    simp [b,np,ny] at i
  have safe : Safe G a I p := by
    refine ⟨base,?_⟩
    intro w k v f i
    apply k.block g u s away
    by_cases e : v = p
    · exact e ▸ f
    have fx : x ∈ removable G w.H 3 := by
      simp only [I,mem_insert,mem_singleton] at i
      rcases i.resolve_left e with rfl|rfl
      · exact Triple.force g k.reach.ready ((k.reach.agree.groups Q).mp yq) t.yq t.dy f axy.symm xy
      exact Triple.force g k.reach.ready ((k.reach.agree.groups R).mp zr) t.zr t.dz f axz.symm xz
    have st := k.reach.ready.focus.stable
    have j := ((k.reach.agree.groups P).mp s.group).five g st fx t.xp
    have d := degIn_le_degree (G := G) (P ∩ w.D ∪ w.H) x
    rw [degIn_union (show Disjoint (P ∩ w.D) w.H from disjoint_compl_right.mono_left
      inter_subset_right),j,t.dx] at d
    exact low_propagates (st.split.1.not_three g) fx (show degIn G w.H x ≤ 3 by omega)
      (k.sub (mem_insert_self ..)) (s.seven.isClique t.xp s.here np.symm)
  obtain ⟨S,k,q,d⟩ := third m u safe
  rcases only t m u k.1 q with rfl|rfl|rfl
  · exact disjoint_left.mp d (mem_insert_self ..) s.here
  · exact disjoint_left.mp d (mem_insert_of_mem (mem_insert_self ..)) t.yq
  exact disjoint_left.mp d (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) t.zr

end V5.B.Bough

end

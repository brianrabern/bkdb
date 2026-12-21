import DisjointSix.Exterior

/-! ## Outer.Mark -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.GallaiForest
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D E H J L Q R S T : Finset V} {v w x y z p h : V} {k : ℕ}

theorem Opt.no_hit (o : Opt G Q h A R) (g : Setting G Q)
    (s : H ⊆ insert h R) (_u : Crit G 3 H)
    (pr : ∀ v ∈ H \ Q, ColOn G ((insert h R).erase v) 3 ∧
      degIn G H v = 3 ∧ degIn G (insert h R) v = 3)
    (p : x ∈ H ∩ Q) (q : z ∈ H ∩ Q) (ne : x ≠ z)
    (px : degIn G (H \ Q) x = 2) (qz : degIn G (H \ Q) z = 2)
    (yq : y ∈ A ∩ Q) (m : v ∈ H \ Q) (a : G.Adj v y) : False := by
  let J := insert h R
  let X := J.erase v
  have nh := o.off
  have vj := s (mem_sdiff.mp m).1
  have vn := (mem_sdiff.mp m).2
  have pr' := pr v m
  have b : Opt G Q v A X := o.moveR vj vn pr'.1 (pr'.2.2.trans (o.right_three g).symm)
  have small := g.hit_bound (show ({v} : Finset V) ⊆ Qᶜ by simp [vn])
    (show Disjoint {v} X by simp [X]) (mem_inter.mp yq).2 (mem_singleton_self v) a
  have sub : H ∩ Q ⊆ X ∩ Q := by
    intro w hw
    obtain ⟨wh,wq⟩ := mem_inter.mp hw
    exact mem_inter.mpr ⟨mem_erase.mpr ⟨by grind,s wh⟩,wq⟩
  have ok (w) (d : w = x ∨ w = z) : degIn G (X \ Q) w = 2 ∧ degIn G (A \ Q) w = 0 := by
    have wq : w ∈ Q := (mem_inter.mp (show w ∈ H ∩ Q by grind)).2
    have dw : degIn G (H \ Q) w = 2 := by grind
    have yv : w ≠ y := by
      intro eq
      exact disjoint_left.mp b.f.2.2.1 (mem_inter.mp yq).1 (mem_inter.mp
        (sub (show y ∈ H ∩ Q by grind))).1
    have nv : ¬ G.Adj w v := fun adj => yv (g.separate vn wq (mem_inter.mp yq).2 adj.symm a)
    have low : anchors G (H \ Q) w ⊆ anchors G (X \ Q) w := by
      intro r hr
      obtain ⟨m,ar⟩ := mem_anchors.mp hr
      obtain ⟨rh,rq⟩ := mem_sdiff.mp m
      exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨by grind,s rh⟩,rq⟩,ar⟩
    have hi : X \ Q ⊆ Qᶜ := fun _ t => mem_compl.mpr (mem_sdiff.mp t).2
    have de := le_antisymm ((degIn_mono hi _).trans (g.contacts wq))
      (dw ▸ (show degIn G (H \ Q) w ≤ degIn G (X \ Q) w from card_le_card low))
    exact ⟨de,g.full_zero wq hi de (b.f.2.2.1.symm.mono_left sdiff_subset)⟩
  obtain ⟨X',A',eq,d,c,c',_,n,e⟩ := g.trade b.f.2.2.1.symm b.f.2.2.2.2 b.f.2.2.2.1 yq small
    (sub p) (sub q) ne ok
  have f : Feasible G univ v A' X' :=
    ⟨mem_univ _,by rw [union_comm,eq,union_comm,b.f.2.1],d.symm,c',c⟩
  have := b.best _ _ _ f vn
  unfold cost at this
  omega

theorem Opt.no_mix (o : Opt G Q h A R) (g : Setting G Q)
    (s : H ⊆ insert h R) (u : Crit G 3 H) (hh : h ∈ H)
    (pr : ∀ v ∈ H \ Q, ColOn G ((insert h R).erase v) 3 ∧
      degIn G H v = 3 ∧ degIn G (insert h R) v = 3)
    (sz : (H ∩ Q).card = 3) (one : ∀ w ∈ H ∩ Q, 1 ≤ degIn G (H \ Q) w) : False := by
  have nh := o.off
  obtain ⟨_,x,xq,z,zq,ne,px,qz⟩ := g.ends (by decide) u (fun _ m => (pr _ m).2.1) sz
    (mem_sdiff.mpr ⟨hh,nh⟩)
  obtain ⟨y,yq⟩ := card_pos.mp (show 0 < (A ∩ Q).card by rw [(o.sizes g).1]; decide)
  let J := insert h R
  let L := H \ Q
  let U := J \ H
  have aj : Disjoint A J := by
    exact disjoint_left.mpr fun v va vj => (mem_insert.mp vj).elim
      (fun e => o.f.notMem_left (e ▸ va)) (disjoint_left.mp o.f.2.2.1 va)
  have yj := disjoint_left.mp aj (mem_inter.mp yq).1
  have y0 {v : V} := o.no_hit (v := v) g s u pr xq zq ne px qz yq
  have sq : J ∩ Q = H ∩ Q := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (inter_subset_inter s (Subset.refl Q))
    have e : J ∩ Q = R ∩ Q := by ext; simp [J]; grind
    rw [e,sz,(o.sizes g).2]
  have uq : U ⊆ Qᶜ := by
    intro w m
    obtain ⟨wj,wh⟩ := mem_sdiff.mp m
    exact mem_compl.mpr fun wq => wh (mem_inter.mp (sq ▸ (show w ∈ J ∩ Q from mem_inter.mpr ⟨wj,wq⟩))).1
  have lu : Disjoint L U := disjoint_left.mpr fun w m n =>
    (mem_sdiff.mp n).2 (mem_sdiff.mp m).1
  have cap (w) (wq : w ∈ H ∩ Q) : degIn G U w + degIn G L w ≤ 2 := by
    have sub : U ∪ L ⊆ Qᶜ := union_subset uq (fun _ m => mem_compl.mpr (mem_sdiff.mp m).2)
    rw [← degIn_union lu.symm]
    exact (degIn_mono sub w).trans (g.contacts (mem_inter.mp wq).2)
  have xa : x ∉ A := disjoint_left.mp aj.symm (s (mem_inter.mp xq).1)
  have x0 := g.full_zero (mem_inter.mp xq).2
    (show L ⊆ Qᶜ from fun _ m => mem_compl.mpr (mem_sdiff.mp m).2) px
    (aj.symm.mono_left (sdiff_subset.trans s))
  have cA := add_vertex (o.f.2.2.2.1.mono (erase_subset y A)) (x := x) (by
    rw [g.row_enter (mem_inter.mp xq).2 (by simp [xa])]
    have e : A.erase y ∩ Q = (A ∩ Q).erase y := by ext; simp
    have r : A.erase y \ Q = A \ Q := by have := (mem_inter.mp yq).2; ext; simp; grind
    rw [r,e,card_erase_of_mem yq,(o.sizes g).1,x0]; decide)
  obtain ⟨w,wm,notin⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,z} : Finset V).card < (H ∩ Q).card by rw [card_pair ne,sz]; decide)
  have cU : ColOn G U 3 := o.f.2.2.2.2.mono (by
    intro v hv
    obtain ⟨vj,vh⟩ := mem_sdiff.mp hv
    exact (mem_insert.mp vj).resolve_left (by grind))
  have cy := add_vertex cU (x := y) (lt_of_le_of_lt
    ((degIn_mono uq _).trans (g.contacts (mem_inter.mp yq).2)) (by decide))
  have cw := add_vertex cy (x := w) (by
    have := cap w wm
    have h1 : 1 ≤ degIn G L w := one _ wm
    have := degree_step (G := G) U w y
    omega)
  have cz := add_vertex cw (x := z) (by
    have := cap z zq
    have h2 : degIn G L z = 2 := qz
    have := degree_step (G := G) U z y
    have := degree_step (G := G) (insert y U) z w
    omega)
  let J' := insert y (J.erase x)
  have lj : L ⊆ J' := by
    intro v hv
    obtain ⟨m,n⟩ := mem_sdiff.mp hv
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => n (e.symm ▸ (mem_inter.mp xq).2),s m⟩)
  have eq : H ∩ Q = {x,z,w} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset xq (insert_subset zq (singleton_subset_iff.mpr wm)))
    have : x ∉ ({z,w} : Finset V) := by simp at notin; simp; grind
    have zz : z ≠ w := by simp at notin; grind
    rw [sz,card_insert_of_notMem this,card_pair zz]
  have co : ColOn G (J' \ L) 3 := cz.mono (by
    intro v hv
    have mt : v ∈ H ∩ Q ↔ v ∈ ({x,z,w} : Finset V) := by rw [eq]
    simp only [mem_inter,mem_insert,mem_singleton] at mt
    simp only [J',U,L,mem_insert,mem_erase,mem_sdiff] at hv ⊢
    grind)
  have cj : ColOn G J' 3 := by
    apply extend_lists co
    intro F b
    have d (v) (_m : v ∈ L) :
        degIn G J' v = degIn G L v + degIn G (J' \ L) v := by
      simpa only [union_sdiff_of_subset lj] using degIn_union (G := G) (disjoint_sdiff (s := L) (t := J')) v
    have le (v) (m : v ∈ L) : degIn G J' v ≤ degIn G (J.erase x) v := by
      apply card_le_card
      intro t ht
      obtain ⟨h,a⟩ := mem_anchors.mp ht
      exact mem_anchors.mpr ⟨(mem_insert.mp h).resolve_left (fun e => y0 m (e ▸ a)),a⟩
    obtain ⟨v,vm⟩ := card_pos.mp (show 0 < (anchors G L x).card by
      change 0 < degIn G (H \ Q) x; omega)
    obtain ⟨vl,a⟩ := mem_anchors.mp vm
    apply listCol_of_surplus (crit_conn_off u g.clique) _ vl
    · have := degIn_erase_lt (G := G) (s (mem_inter.mp xq).1) a.symm
      have h1 : degIn G J v = 3 := (pr v vl).2.2
      have := b _ vl
      have := d _ vl
      have := le _ vl
      change degIn G L v < (F v).card
      unfold J at *
      omega
    intro t ht
    have h1 : degIn G J t = 3 := (pr t ht).2.2
    have := (le _ ht).trans (degIn_mono (erase_subset x J) _)
    have := b _ ht
    have := d _ ht
    change degIn G L t ≤ (F t).card
    omega
  apply g.min.crit.1
  have eq' : insert x (A.erase y) ∪ J' = univ := by
    have e : A ∪ J = univ := o.f.union_insert_right
    ext v
    have mem : v ∈ A ∪ J := e.symm ▸ mem_univ _
    simp only [J',mem_union,mem_insert,mem_erase,mem_univ] at mem ⊢
    grind
  exact eq' ▸ colOn_union_add cA cj
end Moon

end

/-! ## Outer.Live -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.GallaiForest
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D E H J L Q R S T : Finset V} {v w x y z p h : V} {k : ℕ}

def Live (G : SimpleGraph V) [DecidableRel G.Adj] (Q B : Finset V) (h : V) :=
  ∃ A R, Opt G Q h A R ∧ B = R \ Q

theorem Opt.mark (o : Opt G Q h A R) (g : Setting G Q) :
    Disjoint (markSet G R h) Q ∧ Face G univ h A R ∧
    ∀ v ∈ markSet G R h, Opt G Q v A ((insert h R).erase v) := by
  obtain ⟨H,s,u⟩ := exists_crit _ (o.f.not_colOn_right g.min.crit)
  have m : h ∈ H := by
    by_contra no
    exact u.1 (o.f.2.2.2.2.mono fun z hz => (mem_insert.mp (s hz)).resolve_left (by grind))
  have e := mem_sdiff.mpr ⟨m,o.off⟩
  have p := propagation u s g.clique e
    (by rw [erase_insert o.f.notMem_right]; exact o.f.2.2.2.2)
    (fun v hv vn c => (o.right hv vn c).trans (o.right_three g).le)
  have lo := fun v hv => (p v hv).2.1
  have le : H ∩ Q ⊆ R ∩ Q := by
    intro v hv
    obtain ⟨vh,vq⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨(mem_insert.mp (s vh)).resolve_left (by have := o.off; grind),vq⟩
  rcases g.split_core (by decide) u lo e ((card_le_card le).trans (o.sizes g).2.le) with
    ⟨d,k⟩ | ⟨sz,one⟩
  · have b : Block G (insert h R) H :=
      ⟨s,k,fun v hv => (p _ (mem_sdiff.mpr ⟨hv,disjoint_left.mp d hv⟩)).2.2⟩
    have eq := b.mark_eq m
    rw [erase_insert o.f.notMem_right] at eq
    have go (v) (hv : v ∈ H) : Opt G Q v A ((insert h R).erase v) := by
      have n := disjoint_left.mp d hv
      exact o.moveR (s hv) n (p v (mem_sdiff.mpr ⟨hv,n⟩)).1
        ((b.tight _ hv).trans (o.right_three g).symm)
    refine ⟨eq ▸ d,⟨o.f,by rw [eq]; exact ⟨k,b.tight⟩,
      fun {v} hv => (go v (eq ▸ hv)).left_six g,
      fun {v} hv => (go v (eq ▸ hv)).f.not_colOn_left g.min.crit,
      fun v hv => (go v (eq ▸ hv)).f.notMem_left⟩,fun v hv => go v (eq ▸ hv)⟩
  exact (o.no_mix g s u m p sz one).elim

theorem Opt.mark_ext (o : Opt G Q h A R) (g : Setting G Q) :
    markSet G (R \ Q) h = markSet G R h := by
  ext v
  have d := (o.mark g).1
  simp only [markSet,mem_insert,mem_anchors,mem_sdiff]
  refine ⟨fun h => by grind,?_⟩
  rintro (hv|⟨vr,a⟩)
  · exact .inl hv
  exact .inr ⟨⟨vr,disjoint_left.mp d (mem_insert_of_mem (mem_anchors.mpr ⟨vr,a⟩))⟩,a⟩

theorem Setting.law (g : Setting G Q) : Law G (Live G Q) := by
  refine ⟨g.min,?_,?_,?_,?_,?_⟩
  · rintro _ y ⟨A,R,o,rfl⟩ m
    exact o.f.notMem_right (mem_sdiff.mp m).1
  · rintro _ y ⟨A,R,o,rfl⟩
    exact ⟨y,A,R,(o.mark g).2.1,o.mark_ext g⟩
  · rintro _ y ⟨A,R,o,rfl⟩ q w m wr adj
    rw [o.mark_ext g] at m ⊢
    exact (o.mark g).2.1.mark_closed m (mem_insert_of_mem (mem_sdiff.mp wr).1) adj
  · rintro _ y p ⟨A,R,o,rfl⟩ m
    rw [o.mark_ext g] at m
    refine ⟨_,_,(o.mark g).2.2 p m,?_⟩
    have := o.off
    ext; simp; grind
  rintro _ y ⟨A,R,o,rfl⟩ K k s
  rw [o.mark_ext g] at s
  apply g.no _ k
  rw [disjoint_left]
  intro x xq xk
  have d := (o.mark g).1
  have b := (o.mark g).2.1.mark_clique.1
  have le := le_degIn_of_subset (G := G) (v := x)
    (show markSet G R y ⊆ Qᶜ from fun _ m => mem_compl.mpr (disjoint_left.mp d m))
    (fun v hv => k.isClique xk (s hv) (by rintro rfl; exact disjoint_left.mp d hv xq))
  have l := le.trans (g.contacts xq)
  rw [b.card_eq] at l
  contradiction

theorem Opt.moveL (o : Opt G Q h A R) (g : Setting G Q)
    (hv : v ∈ insert h A) (vn : v ∉ Q)
    (c : ColOn G ((insert h A).erase v) 5) (eq : degIn G (insert h A) v = 6) :
    Opt G Q v ((insert h A).erase v) R := by
  refine ⟨o.f.move_left hv c,vn,fun z X Y f n => ?_⟩
  rw [cost_move_left o.f hv,o.left_six g,eq,add_sub_cancel_right]
  exact o.best z X Y f n

theorem Opt.parts (o : Opt G Q h A R) :
    insert h A \ Q = ext Q (R \ Q) ∧ (insert h A) ∩ Q = A ∩ Q := by
  have s := o.f.insert_left_union
  have d := o.f.2.2.1
  have nh := o.off
  have hr := o.f.notMem_right
  constructor
  · ext v
    have hv : v ∈ insert h A ∪ R := by rw [s]; exact mem_univ _
    simp only [mem_insert,mem_union] at hv
    have dis : v ∈ A → v ∉ R := fun a => disjoint_left.mp d a
    simp only [ext,mem_compl,mem_insert,mem_union,mem_sdiff]
    grind
  ext; simp; grind

end Moon

end

/-! ## Outer.Local -/

section
/-! Adapted from the V4 baseline Hyper/CliqueMany.lean, b1_colour.
Only the six vertices need degree bounds and the low clique condition. -/
open Finset BK9.Hyper
namespace Moon
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}
theorem local_colour (wf : WF E) {K : Finset V} (hKc : K.card = 6) {w z : V} (hw : w ∈ K)
    (hz : z ∈ K) (hwz : w ≠ z) (hnE : ({w, z} : Finset V) ∉ E)
    (hpair : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ({u, v} : Finset V) ≠ {w, z} → ({u, v} : Finset V) ∈ E)
    (hKr : ∀ x ∈ K, Rem E 5 x)
    (bound : ∀ x ∈ K, hdeg E x ≤ 6)
    (low : ∀ F ⊆ K, OClique E F → 4 ≤ F.card → ∃ x ∈ F, hdeg E x ≤ 5) : HCol E 5 := by
  classical
  have hpair' : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ¬ (u = w ∧ v = z) → ¬ (u = z ∧ v = w) →
      ({u, v} : Finset V) ∈ E := by
    intro u hu v hv huv h1 h2
    refine hpair u hu v hv huv fun heq => ?_
    have hu' : u ∈ ({w, z} : Finset V) := by
      rw [← heq]
      simp
    have hv' : v ∈ ({w, z} : Finset V) := by
      rw [← heq]
      simp
    rw [mem_insert, mem_singleton] at hu' hv'
    rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
    · exact huv (hu'.trans hv'.symm)
    · exact h1 ⟨hu', hv'⟩
    · exact h2 ⟨hu', hv'⟩
    · exact huv (hu'.trans hv'.symm)
  -- the four other vertices
  obtain ⟨F, hFdef⟩ : ∃ F : Finset V, F = (K.erase w).erase z := ⟨_, rfl⟩
  have hFmem : ∀ x, x ∈ F ↔ x ∈ K ∧ x ≠ w ∧ x ≠ z := by
    intro x
    rw [hFdef, mem_erase, mem_erase]
    tauto
  have hFc : F.card = 4 := by
    rw [hFdef, card_erase_of_mem (mem_erase.mpr ⟨hwz.symm, hz⟩), card_erase_of_mem hw, hKc]
  have hKcase : ∀ x ∈ K, x = w ∨ x = z ∨ x ∈ F := by
    intro x hx
    by_cases h1 : x = w
    · exact Or.inl h1
    · by_cases h2 : x = z
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ((hFmem x).mpr ⟨hx, h1, h2⟩))
  -- the two five-cliques
  have hKz : OClique E (K.erase z) := by
    intro u hu v hv huv
    obtain ⟨huz, huK⟩ := mem_erase.mp hu
    obtain ⟨hvz, hvK⟩ := mem_erase.mp hv
    exact hpair' u huK v hvK huv (fun h => hvz h.2) (fun h => huz h.1)
  have hKw : OClique E (K.erase w) := by
    intro u hu v hv huv
    obtain ⟨huw, huK⟩ := mem_erase.mp hu
    obtain ⟨hvw, hvK⟩ := mem_erase.mp hv
    exact hpair' u huK v hvK huv (fun h => huw h.1) (fun h => hvw h.2)
  have hKzc : (K.erase z).card = 5 := by rw [card_erase_of_mem hz, hKc]
  have hKwc : (K.erase w).card = 5 := by rw [card_erase_of_mem hw, hKc]
  have hFcl : OClique E F := by
    intro u hu v hv huv
    obtain ⟨huK, huw, -⟩ := (hFmem u).mp hu
    obtain ⟨hvK, hvw, -⟩ := (hFmem v).mp hv
    exact hKw u (mem_erase.mpr ⟨huw, huK⟩) v (mem_erase.mpr ⟨hvw, hvK⟩) huv
  have hdw := bound w hw
  have hdz := bound z hz
  -- the edges through `w` or `z` that avoid `F`
  obtain ⟨X, hXdef⟩ : ∃ X : Finset (Finset V),
      X = E.filter (fun g => (w ∈ g ∨ z ∈ g) ∧ ∀ x ∈ g, x ∈ K → x = w ∨ x = z) := ⟨_, rfl⟩
  have hXmem : ∀ g, g ∈ X ↔ g ∈ E ∧ (w ∈ g ∨ z ∈ g) ∧ ∀ x ∈ g, x ∈ K → x = w ∨ x = z := by
    intro g
    rw [hXdef, mem_filter]
  have hXc : X.card ≤ 4 := by
    have hsub : X ⊆ qrest E (K.erase z) w ∪ qrest E (K.erase w) z := by
      intro g hg
      obtain ⟨hgE, hwz', hall⟩ := (hXmem g).mp hg
      rcases hwz' with h | h
      · refine mem_union_left _ (mem_qrest.mpr ⟨hgE, h, fun u' hu' hne heq => ?_⟩)
        obtain ⟨hu'z, hu'K⟩ := mem_erase.mp hu'
        have hu'g : u' ∈ g := by
          rw [heq]
          simp
        rcases hall u' hu'g hu'K with h' | h'
        · exact hne h'
        · exact hu'z h'
      · refine mem_union_right _ (mem_qrest.mpr ⟨hgE, h, fun u' hu' hne heq => ?_⟩)
        obtain ⟨hu'w, hu'K⟩ := mem_erase.mp hu'
        have hu'g : u' ∈ g := by
          rw [heq]
          simp
        rcases hall u' hu'g hu'K with h' | h'
        · exact hu'w h'
        · exact hne h'
    have h1 := qrest_card hKz (mem_erase.mpr ⟨hwz, hw⟩)
    have h2 := qrest_card hKw (mem_erase.mpr ⟨hwz.symm, hz⟩)
    have h3 := (card_le_card hsub).trans (card_union_le _ _)
    omega
  -- each such edge has a member other than `w`, `z`
  have ht : ∀ g ∈ X, ∃ t, t ∈ g ∧ t ≠ w ∧ t ≠ z := by
    intro g hg
    obtain ⟨hgE, -, -⟩ := (hXmem g).mp hg
    by_contra hno
    have hsub : g ⊆ {w, z} := by
      intro t ht
      rw [mem_insert, mem_singleton]
      by_cases h : t = w
      · exact Or.inl h
      · by_cases h' : t = z
        · exact Or.inr h'
        · exact absurd ⟨t, ht, h, h'⟩ hno
    have hcard := wf g hgE
    have hgeq : g = {w, z} := eq_of_subset_of_card_le hsub (by
      rw [card_pair hwz]
      exact hcard)
    exact hnE (hgeq ▸ hgE)
  have : Nonempty V := ⟨w⟩
  choose! t ht1 ht2 ht3 using ht
  obtain ⟨c₀, hc1, hc2⟩ := hKr w hw
  -- the colour of `w` and `z`
  obtain ⟨α, hα, hαn⟩ : ∃ α ∈ range 5, α ∉ X.image (fun g => c₀ (t g)) := by
    apply exists_mem_notMem_of_card_lt_card
    rw [card_range]
    exact lt_of_le_of_lt card_image_le (by omega)
  rw [mem_range] at hα
  -- the lists of the vertices of `F`
  obtain ⟨L, hLdef⟩ : ∃ L : V → Finset ℕ, ∀ f, L f = ((range 5).erase α) \
      ((E.filter fun g => g ∩ K = {f}).image fun g => c₀ (pick f g)) := ⟨_, fun _ => rfl⟩
  have hLc : ∀ f ∈ F, 9 ≤ (L f).card + hdeg E f := by
    intro f hf
    obtain ⟨hfK, hfw, hfz⟩ := (hFmem f).mp hf
    have hsub : qpairs K f ∪ (E.filter fun g => g ∩ K = {f}) ⊆ E.filter fun e => f ∈ e := by
      intro g hg
      rcases mem_union.mp hg with h | h
      · obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp h
        exact mem_filter.mpr ⟨hpair' f hfK u' hu' hne.symm (fun h => hfw h.1)
          (fun h => hfz h.1), by simp⟩
      · obtain ⟨hgE, hgK⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hgE, mem_of_inter_eq hgK⟩
    have hdisj : Disjoint (qpairs K f) (E.filter fun g => g ∩ K = {f}) := by
      rw [disjoint_left]
      intro g hg hg'
      obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp hg
      have hgK := (mem_filter.mp hg').2
      have hmem : u' ∈ ({f, u'} : Finset V) ∩ K := mem_inter.mpr ⟨by simp, hu'⟩
      rw [hgK, mem_singleton] at hmem
      exact hne hmem
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at h1
    have h2 := qpairs_card (Q := K) hfK
    have h3 : ((E.filter fun g => g ∩ K = {f}).image fun g => c₀ (pick f g)).card
        ≤ (E.filter fun g => g ∩ K = {f}).card := card_image_le
    have h4 := le_card_sdiff ((E.filter fun g => g ∩ K = {f}).image fun g => c₀ (pick f g))
      ((range 5).erase α)
    rw [card_erase_of_mem (mem_range.mpr hα), card_range] at h4
    have h5 : hdeg E f = (E.filter fun e => f ∈ e).card := rfl
    rw [hLdef f]
    omega
  -- Hall's condition
  have hall : ∀ K' ⊆ F, K'.card ≤ (K'.biUnion L).card := by
    intro K' hK'
    have hle := card_le_card hK'
    rw [hFc] at hle
    have hone : ∀ u ∈ K', (L u).card ≤ (K'.biUnion L).card := fun u hu =>
      card_le_card (subset_biUnion_of_mem L hu)
    rcases K'.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    · by_cases h3 : K'.card ≤ 3
      · have := hone u hu
        have := hLc u (hK' hu)
        have := bound u ((hFmem _).mp (hK' hu)).1
        omega
      · obtain ⟨x, hx, hx5⟩ := low K' (fun x hx => ((hFmem x).mp (hK' hx)).1)
          (fun u hu v hv => hFcl _ (hK' hu) _ (hK' hv)) (by omega)
        have := hone x hx
        have := hLc x (hK' hx)
        omega
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ f ∈ F, γ f < 5 ∧ γ f ≠ α ∧ ∀ g ∈ E, g ∩ K = {f} → c₀ (pick f g) ≠ γ f := by
    intro f hf
    have hmem := hγ1 f hf
    rw [hLdef f, mem_sdiff, mem_erase, mem_range] at hmem
    exact ⟨hmem.1.2, hmem.1.1, fun g hg hgK heq =>
      hmem.2 (mem_image.mpr ⟨g, mem_filter.mpr ⟨hg, hgK⟩, heq⟩)⟩
  -- the colouring
  obtain ⟨col, hcol⟩ : ∃ col : V → ℕ, ∀ v, col v =
      if v = w ∨ v = z then α else if v ∈ F then γ v else c₀ v := ⟨_, fun _ => rfl⟩
  have hcw : col w = α := by
    rw [hcol]
    simp
  have hcz : col z = α := by
    rw [hcol]
    simp
  have hcF : ∀ f ∈ F, col f = γ f := by
    intro f hf
    obtain ⟨-, hfw, hfz⟩ := (hFmem f).mp hf
    rw [hcol]
    simp only [hfw, hfz, or_self, hf, ite_false, ite_true]
  have hcO : ∀ x, x ∉ K → col x = c₀ x := by
    intro x hx
    have hxw : x ≠ w := by
      rintro rfl
      exact hx hw
    have hxz : x ≠ z := by
      rintro rfl
      exact hx hz
    have hxF : x ∉ F := fun h => hx ((hFmem x).mp h).1
    rw [hcol]
    simp only [hxw, hxz, or_self, hxF, ite_false]
  refine ⟨col, fun v => ?_, fun g hg => ?_⟩
  · rw [hcol]
    split_ifs with h1 h2
    · exact hα
    · exact (hγ v h2).1
    · exact hc1 v
  · by_cases hf : ∃ f ∈ g, f ∈ F
    · obtain ⟨f, hfg, hfF⟩ := hf
      obtain ⟨hfK, hfw, hfz⟩ := (hFmem f).mp hfF
      by_cases hx : ∃ x ∈ g, x ∈ K ∧ x ≠ f
      · obtain ⟨x, hxg, hxK, hxf⟩ := hx
        refine ⟨x, hxg, f, hfg, ?_⟩
        rw [hcF f hfF]
        rcases hKcase x hxK with h | h | hxF
        · rw [h, hcw]
          exact (hγ f hfF).2.1.symm
        · rw [h, hcz]
          exact (hγ f hfF).2.1.symm
        · rw [hcF x hxF]
          exact fun h => hxf (hγ2 (mem_coe.mpr hxF) (mem_coe.mpr hfF) h)
      · have hgK : g ∩ K = {f} := by
          ext x
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hxg, hxK⟩
            by_contra hxf
            exact hx ⟨x, hxg, hxK, hxf⟩
          · rintro rfl
            exact ⟨hfg, hfK⟩
        obtain ⟨hp1, hp2⟩ := pick_spec (wf g hg) hfg
        have hpK : pick f g ∉ K := fun h => hx ⟨_, hp1, h, hp2⟩
        refine ⟨pick f g, hp1, f, hfg, ?_⟩
        rw [hcO _ hpK, hcF f hfF]
        exact (hγ f hfF).2.2 g hg hgK
    · have hnoF : ∀ x ∈ g, x ∈ K → x = w ∨ x = z := by
        intro x hxg hxK
        rcases hKcase x hxK with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd ⟨x, hxg, h⟩ hf
      by_cases hwzg : w ∈ g ∨ z ∈ g
      · have hgX : g ∈ X := (hXmem g).mpr ⟨hg, hwzg, hnoF⟩
        have htK : t g ∉ K := fun h =>
          (hnoF _ (ht1 g hgX) h).elim (ht2 g hgX) (ht3 g hgX)
        have hne : c₀ (t g) ≠ α := fun h => hαn (mem_image.mpr ⟨g, hgX, h⟩)
        rcases hwzg with h | h
        · refine ⟨t g, ht1 g hgX, w, h, ?_⟩
          rw [hcO _ htK, hcw]
          exact hne
        · refine ⟨t g, ht1 g hgX, z, h, ?_⟩
          rw [hcO _ htK, hcz]
          exact hne
      · have hwg : w ∉ g := fun h => hwzg (Or.inl h)
        have hzg : z ∉ g := fun h => hwzg (Or.inr h)
        obtain ⟨a, ha, b, hb, hab⟩ := hc2 g (mem_del.mpr ⟨hg, hwg⟩)
        have hout : ∀ x ∈ g, x ∉ K := fun x hxg hxK =>
          (hnoF x hxg hxK).elim (fun h : x = w => hwg (h ▸ hxg)) (fun h : x = z => hzg (h ▸ hxg))
        refine ⟨a, ha, b, hb, ?_⟩
        rw [hcO a (hout a ha), hcO b (hout b hb)]
        exact hab

end Moon

end

/-! ## Outer.Frame -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.GallaiForest
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D E H J L Q R S T : Finset V} {v w x y z p h : V} {k : ℕ}

open BK9.Hyper
structure Frame (G : SimpleGraph V) [DecidableRel G.Adj] (Q E S : Finset V) : Prop where
  g : Setting G Q
  out : E ⊆ Qᶜ
  sub : S ⊆ Q
  size : S.card = 5
  no : ¬ ColOn G (E ∪ S) 5
  rem : ∃ v, Rem (edgeFam G (E ∪ S)) 5 v
  bd : ∀ v ∈ E, Rem (edgeFam G (E ∪ S)) 5 v → degIn G (E ∪ S) v ≤ 6
  mat : Paired G (fun v => v ∈ E ∧ Rem (edgeFam G (E ∪ S)) 5 v ∧ degIn G (E ∪ S) v = 6)

theorem Opt.frame (o : Opt G Q h A R) (g : Setting G Q) (m : Paired G (Live G Q (R \ Q))) :
    Frame G Q ((insert h A) \ Q) (A ∩ Q) := by
  have eq : insert h A \ Q ∪ A ∩ Q = insert h A := by
    rw [← o.parts.2]; ext; simp
  have no := o.f.not_colOn_left g.min.crit
  refine ⟨g,by simp,inter_subset_right,(o.sizes g).1,?_,?_,?_,?_⟩ <;> rw [eq]
  · exact no
  · exact ⟨h,(rem_edgeFam_iff no).mpr ⟨mem_insert_self _ _,by
      rw [erase_insert o.f.notMem_left]; exact o.f.2.2.2.1⟩⟩
  · intro v hv r
    obtain ⟨a,b⟩ := mem_sdiff.mp hv
    exact (o.left a b ((rem_edgeFam_iff no).mp r).2).trans (o.left_six g).le
  have go (v) (l : v ∈ insert h A \ Q ∧ Rem (edgeFam G (insert h A)) 5 v ∧
      degIn G (insert h A) v = 6) : Live G Q (R \ Q) v := by
    obtain ⟨a,b⟩ := mem_sdiff.mp l.1
    exact ⟨_,_,o.moveL g a b ((rem_edgeFam_iff no).mp l.2.1).2 l.2.2,rfl⟩
  exact fun x y z a b c => m _ _ _ (go x a) (go y b) (go z c)

theorem Setting.rows (g : Setting G Q) (s : E ⊆ Qᶜ) : Rows Q (anchors G E) := by
  refine ⟨fun i hi => (card_le_card (filter_subset_filter _ s)).trans (g.contacts hi),?_⟩
  intro i hi j hj v a b
  obtain ⟨e,x⟩ := mem_anchors.mp a
  exact g.separate (mem_compl.mp (s e)) hi hj x.symm (mem_anchors.mp b).2.symm

theorem Frame.dis (a : Frame G Q E S) : Disjoint E S :=
  disjoint_left.mpr fun _ e s => mem_compl.mp (a.out e) (a.sub s)

theorem Frame.no6 (a : Frame G Q E S) {K : Finset V} (n : K.card = 6)
    (c : OClique (edgeFam G (E ∪ S)) K) : False := by
  obtain ⟨s,k⟩ := isNClique_of_oclique_edgeFam n c
  apply a.g.no _ k
  rw [disjoint_left]
  intro i iq ik
  obtain ⟨v,vk,vs⟩ := exists_mem_notMem_of_card_lt_card (show S.card < K.card by rw [n,a.size]; decide)
  have vn := mem_compl.mp (a.out ((mem_union.mp (s vk)).resolve_right vs))
  have one (x) (xk : x ∈ K) (xq : x ∈ Q) : x = i :=
    a.g.separate vn xq iq (k.isClique vk xk (by grind)) (k.isClique vk ik (by grind))
  have le := le_degIn_of_subset (G := G) (v := i) (show K.erase i ⊆ Qᶜ by
    intro x hx; obtain ⟨ne,l⟩ := mem_erase.mp hx; exact mem_compl.mpr fun h => ne (one _ l h))
    (fun x hx => k.isClique ik (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm)
  have l := le.trans (a.g.contacts iq)
  rw [card_erase_of_mem ik,n] at l
  contradiction

theorem Frame.col (a : Frame G Q E S) : ColOn G E 5 := by
  by_contra nc
  have extv (v) (r : Rem (edgeFam G (E ∪ S)) 5 v) : v ∈ E := by
    obtain ⟨m,c⟩ := (rem_edgeFam_iff a.no).mp r
    by_contra n
    exact nc (c.mono fun x hx => mem_erase.mpr ⟨by grind,mem_union_left _ hx⟩)
  have high (v) (r : Rem (edgeFam G (E ∪ S)) 5 v) (d : hdeg (edgeFam G (E ∪ S)) v = 6) :=
    And.intro (extv _ r) (And.intro r ((hdeg_edgeFam (G := G) ((rem_edgeFam_iff a.no).mp r).1).symm.trans d))
  obtain ⟨K,n,c⟩ := hyperMatching _ (wf_edgeFam (G := G) (E ∪ S))
    (fun l => a.no (colOn_of_hcol_edgeFam l)) a.rem
    (fun v r => (hdeg_edgeFam ((rem_edgeFam_iff a.no).mp r).1).le.trans (a.bd _ (extv v r) r))
    (fun x y z rx dx ry dy rz dz xy xz => a.mat _ _ _ (high x rx dx) (high y ry dy)
      (high z rz dz) (oadj_edgeFam_iff.mp xy).2.2 (oadj_edgeFam_iff.mp xz).2.2)
  exact a.no6 n c
end Moon

end

/-! ## Outer.Glue -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.GallaiForest
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D E H J L Q R S T : Finset V} {v w x y z p h : V} {k : ℕ}

open BK9.Hyper
omit [Fintype V] in
theorem Sol.glue (d : Disjoint E Q) (s : Sol (edgeFam G E) Q (anchors G E) 5) :
    ∃ S ⊆ Q, S.card = 5 ∧ ColOn G (E ∪ S) 5 := by
  obtain ⟨c,b,e,f,u,t⟩ := s
  let S := univ.image f
  let g := Function.invFun f
  have inv : ∀ i, g (f i) = i := Function.leftInverse_invFun f.injective
  let l := fun v => if v ∈ E then c v else (g v).val
  have eq (i) : l (f i) = i.val := by simp [l,disjoint_right.mp d (u i),inv]
  have edge (v) (hv : v ∈ E) (w) (hw : w ∈ E ∪ S) (a : G.Adj v w) : l v ≠ l w := by
    have lv : l v = c v := ite_eq_left hv
    rw [lv]
    rcases mem_union.mp hw with ew|sw
    · rw [show l w = c w from ite_eq_left ew]
      obtain ⟨x,hx,y,hy,ne⟩ := e _ (pair_mem_edgeFam.mpr ⟨hv,ew,a⟩)
      simp only [mem_insert,mem_singleton] at hx hy
      grind
    obtain ⟨i,_,rfl⟩ := mem_image.mp sw
    rw [eq]
    exact t i v (mem_anchors.mpr ⟨hv,a.symm⟩)
  refine ⟨S, image_subset_iff.mpr fun i _ => u i,by simp [S,card_image_of_injective _ f.injective],
    l,fun v _ => by unfold l; split; exact b _; exact (g v).isLt,?_⟩
  intro v hv w hw a
  rcases mem_union.mp hv with ev|sv
  · exact edge _ ev _ hw a
  rcases mem_union.mp hw with ew|sw
  · exact (edge _ ew _ hv a.symm).symm
  obtain ⟨i,_,rfl⟩ := mem_image.mp sv
  obtain ⟨j,_,rfl⟩ := mem_image.mp sw
  rw [eq,eq]
  exact fun h => a.ne (congrArg f (Fin.ext h))

omit [Fintype V] in
theorem Sol.glue_all (d : Disjoint E S) (n : S.card = 5)
    (s : Sol (edgeFam G E) S (anchors G E) 5) : ColOn G (E ∪ S) 5 := by
  obtain ⟨T,u,k,c⟩ := s.glue d
  rwa [eq_of_subset_of_card_le u (by omega)] at c

theorem Setting.sol (g : Setting G Q) (s : S ⊆ Q) (n : S.card = 5)
    (a : ColOn G (E ∪ S) 5) : Sol (edgeFam G E) Q (anchors G E) 5 := by
  obtain ⟨c,b,p⟩ := a
  have inj : Set.InjOn c ↑S := fun x hx y hy eq => by
    by_contra ne
    exact p _ (mem_union_right _ hx) _ (mem_union_right _ hy) (g.eight.isClique (s hx) (s hy) ne) eq
  have all : S.image c = range 5 := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun x hx => mem_range.mpr (b _ (mem_union_right _ hx)))
    (by rw [card_range,card_image_of_injOn inj,n])
  have pick (i : Fin 5) : ∃ x ∈ S, c x = i.val := mem_image.mp (by rw [all]; exact mem_range.mpr i.isLt)
  choose f hf cf using pick
  let l := fun v => if v ∈ E then c v else 0
  refine ⟨l,fun v => by unfold l; split; exact b _ (mem_union_left _ ‹_›); decide,?_,
    ⟨f,fun i j h => Fin.ext ((cf i).symm.trans ((congrArg c h).trans (cf j)))⟩,
    fun i => s (hf i),?_⟩
  · intro e he
    obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp he
    obtain ⟨u,a⟩ := mem_filter.mp m
    obtain ⟨hx,hy⟩ := mem_product.mp u
    change x ∈ E at hx
    change y ∈ E at hy
    refine ⟨x,by simp,y,by simp,?_⟩
    rw [show l x = c x from ite_eq_left hx,show l y = c y from ite_eq_left hy]
    exact p _ (mem_union_left _ hx) _ (mem_union_left _ hy) a
  intro i v hv
  obtain ⟨ve,adj⟩ := mem_anchors.mp hv
  rw [show l v = c v from ite_eq_left ve,← cf i]
  exact (p _ (mem_union_right _ (hf i)) _ (mem_union_left _ ve) adj).symm

omit [Fintype V] in
theorem can_eq :
    Can (edgeFam G E) Q (anchors G E) 5 v ↔
    Sol (edgeFam G (E.erase v)) Q (anchors G (E.erase v)) 5 := by
  have eq : Drop (anchors G E) v = anchors G (E.erase v) := by
    funext i; ext; simp [Drop,mem_anchors,and_assoc]
  rw [Can,del_edgeFam,eq]
end Moon

end

/-! ## Outer.Pair -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.GallaiForest
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D E H J L Q R S T : Finset V} {v w x y z p h : V} {k : ℕ}

open BK9.Hyper
variable {i j u : V}
theorem Frame.singles (a : Frame G Q E S) (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
    (si : degIn G E i ≤ 1) (sj : degIn G E j ≤ 1) :
    ∃ u v, anchors G E i = {u} ∧ anchors G E j = {v} ∧ u ≠ v := by
  obtain ⟨c,b,e⟩ := hcol_edgeFam_of_colOn (by decide : 0 < 5) a.col
  have r := (a.g.rows a.out).mono a.sub
  have nd : ¬ Disjoint ((anchors G E i).image c) ((anchors G E j).image c) := fun d =>
    a.no ((solve_two r a.size.ge hi hj ne (card_image_le.trans si) (card_image_le.trans sj)
      d b e).glue_all a.dis a.size)
  obtain ⟨_,x,y⟩ := not_disjoint_iff.mp nd
  obtain ⟨u,hu,_⟩ := mem_image.mp x
  obtain ⟨v,hv,_⟩ := mem_image.mp y
  exact ⟨u,v,(eq_of_subset_of_card_le (singleton_subset_iff.mpr hu) (by rw [card_singleton]; exact si)).symm,
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) (by rw [card_singleton]; exact sj)).symm,
    by rintro rfl; exact ne (r.sep _ hi _ hj _ hu hv)⟩

omit [Fintype V] in
def extra (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset V) (u v : V) :=
  insert ({u,v} : Finset V) (edgeFam G E)

theorem cover (g : Setting G Q) (s : S ⊆ Q) (n : S.card = 5) (d : E ⊆ Qᶜ)
    (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) (si : anchors G E i ⊆ {u})
    (sj : anchors G E j ⊆ {v}) (c : HCol (edgeFam G E) 5)
    (e : u ∈ E → v ∈ E → HCol (extra G E u v) 5) : ColOn G (E ∪ S) 5 := by
  have ok : ∃ f : V → ℕ, (∀ x, f x < 5) ∧
      (∀ t ∈ edgeFam G E, ∃ x ∈ t, ∃ y ∈ t, f x ≠ f y) ∧ (u ∈ E → v ∈ E → f u ≠ f v) := by
    by_cases both : u ∈ E ∧ v ∈ E
    · obtain ⟨f,b,p⟩ := e both.1 both.2
      obtain ⟨x,hx,y,hy,t⟩ := p _ (mem_insert_self _ _)
      simp only [mem_insert,mem_singleton] at hx hy
      exact ⟨f,b,fun _ h => p _ (mem_insert_of_mem h),by grind⟩
    obtain ⟨f,b,p⟩ := c
    exact ⟨f,b,p,by grind⟩
  obtain ⟨f,b,p,q⟩ := ok
  have dis : Disjoint ((anchors G E i).image f) ((anchors G E j).image f) := by
    rw [disjoint_left]
    intro _ x y
    obtain ⟨a,ha,rfl⟩ := mem_image.mp x
    obtain ⟨b,hb,eq⟩ := mem_image.mp y
    obtain rfl := mem_singleton.mp (si ha)
    obtain rfl := mem_singleton.mp (sj hb)
    exact q (mem_anchors.mp ha).1 (mem_anchors.mp hb).1 eq.symm
  have sol := solve_two ((g.rows d).mono s) n.ge hi hj ne
    (card_image_le.trans ((card_le_card si).trans (card_singleton _).le))
    (card_image_le.trans ((card_le_card sj).trans (card_singleton _).le)) dis b p
  exact sol.glue_all (disjoint_left.mpr fun _ a l => mem_compl.mp (d a) (s l)) n

structure Pair (G : SimpleGraph V) [DecidableRel G.Adj] (Q E S : Finset V) (u v : V) : Prop
    extends Frame G Q E S where
  ne : u ≠ v
  rows : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ anchors G E i = {u} ∧ anchors G E j = {v}

theorem Pair.endpoints (a : Pair G Q E S u v) :
    u ∈ E ∧ v ∈ E ∧ (∀ x, x = u ∨ x = v → 1 ≤ degIn G S x) := by
  obtain ⟨i,hi,j,hj,_,si,sj⟩ := a.rows
  obtain ⟨m,e⟩ := mem_anchors.mp (show u ∈ anchors G E i by simp [si])
  obtain ⟨l,f⟩ := mem_anchors.mp (show v ∈ anchors G E j by simp [sj])
  refine ⟨m,l,?_⟩
  rintro x (rfl|rfl)
  · exact card_pos.mpr ⟨_,mem_anchors.mpr ⟨hi,e.symm⟩⟩
  exact card_pos.mpr ⟨_,mem_anchors.mpr ⟨hj,f.symm⟩⟩

theorem Pair.fail (a : Pair G Q E S u v) : ¬ HCol (extra G E u v) 5 := by
  obtain ⟨i,hi,j,hj,ne,si,sj⟩ := a.rows
  exact fun c => a.no (cover a.g a.sub a.size a.out hi hj ne si.le sj.le
    (hcol_edgeFam_of_colOn (by decide) a.col) (fun _ _ => c))

theorem Pair.remU (a : Pair G Q E S u v) : Rem (extra G E u v) 5 u := by
  obtain ⟨c,b,p⟩ := hcol_edgeFam_of_colOn (by decide : 0 < 5) a.col
  refine ⟨c,b,fun e h => p e ?_⟩
  obtain ⟨m,n⟩ := mem_filter.mp h
  exact (mem_insert.mp m).resolve_left (by rintro rfl; simp at n)
end Moon

end

/-! ## Outer.Lift -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.GallaiForest
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D E H J L Q R S T : Finset V} {v w x y z p h : V} {k : ℕ}

open BK9.Hyper
variable {u : V}
theorem Pair.lift (a : Pair G Q E S u v) (r : Rem (extra G E u v) 5 x) :
    x ∈ E ∧ Rem (edgeFam G (E ∪ S)) 5 x := by
  have sub : edgeFam G (E.erase x) ⊆ del (extra G E u v) x := by
    rw [← del_edgeFam]
    intro e he
    exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp he).1,(mem_filter.mp he).2⟩
  have both (xu : u ≠ x) (xv : v ≠ x) : HCol (extra G (E.erase x) u v) 5 := by
    apply HCol.mono r
    exact insert_subset (mem_filter.mpr ⟨mem_insert_self _ _,by simp [Ne.symm xu,Ne.symm xv]⟩) sub
  have xe : x ∈ E := by
    by_contra n
    have us := a.endpoints.1
    have vs := a.endpoints.2.1
    have f := both (by grind) (by grind)
    rw [erase_eq_of_notMem n] at f
    exact a.fail f
  obtain ⟨i,hi,j,hj,ne,si,sj⟩ := a.rows
  have sm (z : V) : anchors G (E.erase x) z ⊆ anchors G E z :=
    filter_subset_filter _ (erase_subset _ _)
  refine ⟨xe,(rem_edgeFam_iff a.no).mpr ⟨mem_union_left _ xe,?_⟩⟩
  rw [show (E ∪ S).erase x = E.erase x ∪ S by
    have := disjoint_left.mp a.dis xe; ext; simp; grind]
  exact cover a.g a.sub a.size ((erase_subset x E).trans a.out) hi hj ne
    ((sm i).trans si.le) ((sm j).trans sj.le) (HCol.mono r sub)
    (fun m n => both (mem_erase.mp m).1 (mem_erase.mp n).1)

theorem Pair.degrees (a : Pair G Q E S u v) (r : Rem (extra G E u v) 5 x) :
    hdeg (extra G E u v) x ≤ degIn G (E ∪ S) x ∧ degIn G (E ∪ S) x ≤ 6 := by
  obtain ⟨xe,t⟩ := a.lift r
  refine ⟨?_,a.bd x xe t⟩
  rw [degIn_union a.dis,← hdeg_edgeFam xe,extra,hdeg,filter_insert]
  split
  · rename_i h
    exact (card_insert_le _ _).trans (Nat.add_le_add_left (a.endpoints.2.2 x (by simpa using h)) _)
  exact Nat.le_add_right _ _

theorem Pair.chain (a : Pair G Q E S u v) : Branch.Chain (extra G E u v) := by
  let H := extra G E u v
  have tr (x) (h : High H x) : x ∈ E ∧ Rem (edgeFam G (E ∪ S)) 5 x ∧ degIn G (E ∪ S) x = 6 := by
    obtain ⟨b,d⟩ := a.degrees h.1
    exact ⟨(a.lift h.1).1,(a.lift h.1).2,le_antisymm d (h.2 ▸ b)⟩
  have edge {p x} (e : OAdj H p x) : G.Adj p x ∨ (p = u ∧ x = v) ∨ (p = v ∧ x = u) := by
    rcases mem_insert.mp e.2 with m|m
    · have h : p ∈ ({u,v} : Finset V) := by rw [← m]; simp
      have l : x ∈ ({u,v} : Finset V) := by rw [← m]; simp
      have := e.1
      simp only [mem_insert,mem_singleton] at h l
      grind
    exact .inl (pair_mem_edgeFam.mp m).2.2
  have matchG {p x y} (hp : High H p) (hx : High H x) (hy : High H y) :=
    a.mat p x y (tr _ hp) (tr _ hx) (tr _ hy)
  have tip {p x y} (hp : High H p) (hx : High H x) (hy : High H y)
      (ex : OAdj H p x) (ey : OAdj H p y) (n : x ≠ y) : p = u ∨ p = v := by
    have := matchG hp hx hy
    have := edge ex
    have := edge ey
    grind
  refine ⟨?_,?_,?_⟩
  · intro p x y z hp hx hy hz ex ey ez xy xz yz
    have := matchG hp hx hy
    have := matchG hp hx hz
    have := matchG hp hy hz
    have := edge ex
    have := edge ey
    have := edge ez
    grind
  · intro x y z w hx hy hz xy xz yz _ _ _
    have := tip hx hy hz xy xz yz.1
    have := tip hy hx hz xy.symm yz xz.1
    have := tip hz hx hy xz.symm yz.symm xy.1
    have := xy.1
    have := xz.1
    have := yz.1
    grind
  intro T ht hh tt
  have ends (p) (h : p ∈ T) : p = u ∨ p = v := by
    obtain ⟨x,m,y,n,ne,ex,ey⟩ := tt _ h
    exact tip (hh p h) (hh _ m) (hh _ n) ex ey ne
  obtain ⟨p,h⟩ := ht
  obtain ⟨x,m,y,n,ne,ex,ey⟩ := tt _ h
  have := ends _ h
  have := ends _ m
  have := ends _ n
  have := ex.1
  have := ey.1
  grind
end Moon

end

/-! ## Outer.Dense -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.GallaiForest
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D E H J L Q R S T : Finset V} {v w x y z p h : V} {k : ℕ}

open BK9.Hyper
variable {u : V}
theorem Pair.impossible (a : Pair G Q E S u v) : False := by
  have hyp : Branch.Hyp (extra G E u v) := by
    refine ⟨⟨?_,a.fail,⟨u,a.remU⟩,fun x r => (a.degrees r).1.trans (a.degrees r).2⟩,a.chain⟩
    intro e m
    rcases mem_insert.mp m with rfl|m
    · exact (card_pair a.ne).ge
    exact wf_edgeFam E e m
  obtain ⟨K,n,c⟩ := Branch.five V _ hyp
  let F := edgeFam G (E ∪ S)
  have pair (x) (hx : x ∈ K) (y) (hy : y ∈ K) (ne : x ≠ y) :
      ({x,y} : Finset V) = {u,v} ∨ ({x,y} : Finset V) ∈ F := by
    rcases mem_insert.mp (c x hx y hy ne) with p|p
    · exact .inl p
    obtain ⟨l,r,e⟩ := pair_mem_edgeFam.mp p
    exact .inr (pair_mem_edgeFam.mpr ⟨mem_union_left _ l,mem_union_left _ r,e⟩)
  have ob : u ∈ K ∧ v ∈ K ∧ ({u,v} : Finset V) ∉ F := by
    by_contra bad
    apply a.no6 n
    intro x hx y hy ne
    rcases pair x hx y hy ne with p|p
    · rw [p]
      have sub : ({u,v} : Finset V) ⊆ K := by rw [← p]; exact insert_subset hx (singleton_subset_iff.mpr hy)
      exact of_not_not fun b => bad ⟨sub (by simp),sub (by simp),b⟩
    exact p
  have rem := Branch.b1_all_rem hyp n c ob.1 a.remU
  have bd (x) (hx : x ∈ K) : hdeg F x ≤ 6 := by
    obtain ⟨l,r⟩ := a.lift (rem _ hx)
    exact (hdeg_edgeFam (mem_union_left S l)).le.trans (a.bd _ l r)
  apply a.no
  apply colOn_of_hcol_edgeFam
  refine local_colour (wf_edgeFam _) n ob.1 ob.2.1 a.ne ob.2.2
    (fun x hx y hy ne h => (pair _ hx _ hy ne).resolve_left h)
    (fun x hx => (a.lift (rem _ hx)).2) bd ?_
  intro T s k t
  by_contra! hi
  have live (x) (m : x ∈ T) : x ∈ E ∧ Rem F 5 x ∧ degIn G (E ∪ S) x = 6 := by
    obtain ⟨l,r⟩ := a.lift (rem _ (s m))
    refine ⟨l,r,?_⟩
    rw [← hdeg_edgeFam (mem_union_left S l)]
    exact le_antisymm (bd _ (s m)) (hi _ m)
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp (by omega : 2 < T.card)
  exact yz (a.mat _ _ _ (live _ hx) (live _ hy) (live _ hz)
    (pair_mem_edgeFam.mp (k _ hx _ hy xy)).2.2 (pair_mem_edgeFam.mp (k _ hx _ hz xz)).2.2)

theorem Frame.dense (a : Frame G Q E S) : (S \ Full G Q E).card ≤ 1 := by
  have sm (x) (hx : x ∈ S \ Full G Q E) : x ∈ S ∧ degIn G E x ≤ 1 := by
    obtain ⟨m,l⟩ := mem_sdiff.mp hx
    have n : degIn G E x ≠ 2 := fun h => l (mem_filter.mpr ⟨a.sub m,h⟩)
    have t : degIn G E x ≤ 2 := (a.g.rows a.out).size x (a.sub m)
    exact ⟨m,by omega⟩
  rw [card_le_one]
  intro i hi j hj
  by_contra ne
  obtain ⟨m,s⟩ := sm i hi
  obtain ⟨l,t⟩ := sm j hj
  obtain ⟨u,v,p,q,h⟩ := a.singles m l ne s t
  exact Pair.impossible (u := u) (v := v) ⟨a,h,i,m,j,l,ne,p,q⟩
end Moon

end

/-! ## Outer.Many -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.GallaiForest
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D E H J L Q R S T : Finset V} {v w x y z p h : V} {k : ℕ}

open BK9.Hyper
theorem Opt.partition (o : Opt G Q h A R) :
    Q ⊆ (A ∩ Q) ∪ (R ∩ Q) := by
  intro x hx
  have ne : x ≠ h := by rintro rfl; exact o.off hx
  have m : x ∈ A ∪ R := by rw [o.f.2.1]; simp [ne]
  simp at m ⊢
  grind

theorem Opt.many (o : Opt G Q h A R) (g : Setting G Q) (m : Paired G (Live G Q (R \ Q))) :
    R ∩ Q ⊆ Full G Q (insert h A \ Q) := by
  let E := insert h A \ Q
  let S := A ∩ Q
  let D := S ∩ Full G Q E
  let U := D \ anchors G Q h
  have a := o.frame g m
  have n : 4 ≤ D.card := by
    have l := a.dense
    have b := card_sdiff_add_card_inter S (Full G Q E)
    change (S \ Full G Q E).card ≤ 1 at l
    have f : S.card = 5 := a.size
    unfold D; omega
  have k : (anchors G Q h).card ≤ 1 := g.min.childMinimal.degIn_eight_le_one Q g.eight h o.off
  have t : 1 < U.card := by
    have b := card_le_card_sdiff_add_card (s := D) (t := anchors G Q h)
    unfold U; omega
  have ok (x) (hx : x ∈ U) : x ∈ A ∩ Q ∧ degIn G (A \ Q) x = 2 ∧ degIn G (R \ Q) x = 0 := by
    obtain ⟨u,l⟩ := mem_sdiff.mp hx
    obtain ⟨s,f⟩ := mem_inter.mp u
    obtain ⟨q,b⟩ := mem_filter.mp f
    have eq : anchors G E x = anchors G (A \ Q) x := by
      have ne : ¬ G.Adj x h := fun e => l (mem_anchors.mpr ⟨q,e.symm⟩)
      ext; simp [E,mem_anchors]; grind
    change (anchors G E x).card = 2 at b
    rw [eq] at b
    exact ⟨s,b,g.full_zero q (show A \ Q ⊆ Qᶜ by simp) b
      (o.f.2.2.1.mono_left sdiff_subset)⟩
  intro y hy
  have q := (mem_inter.mp hy).2
  refine mem_filter.mpr ⟨q,?_⟩
  have le : degIn G E y ≤ 2 := (g.rows a.out).size y q
  by_contra ne
  change degIn G E y ≠ 2 at ne
  have b : degIn G (A \ Q) y ≤ 1 :=
    (degIn_mono (show A \ Q ⊆ E by intro z hz; simp [E] at *; grind) _).trans (by omega)
  obtain ⟨x,hx,z,hz,xz⟩ := one_lt_card.mp t
  obtain ⟨A',R',eq,d,c,r,sz,_,less⟩ :=
    g.trade o.f.2.2.1 o.f.2.2.2.1 o.f.2.2.2.2 hy b (ok _ hx).1 (ok _ hz).1 xz
      (by rintro w (rfl|rfl); exact (ok _ hx).2; exact (ok _ hz).2)
  have v := o.best h A' R' ⟨mem_univ _,eq.trans o.f.2.1,d,c,r⟩ o.off
  unfold cost at v
  omega

theorem Opt.sparse (o : Opt G Q h A R) (g : Setting G Q) (m : Paired G (Live G Q (R \ Q))) :
    Q \ Full G Q (insert h A \ Q) ⊆ A ∩ Q ∧ (Q \ Full G Q (insert h A \ Q)).card ≤ 1 := by
  have l : Q \ Full G Q (insert h A \ Q) ⊆ A ∩ Q := by
    intro x hx
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (o.partition u)).resolve_right fun e => v (o.many g m e)
  exact ⟨l,(card_le_card (show Q \ Full G Q (insert h A \ Q) ⊆ (A ∩ Q) \ Full G Q (insert h A \ Q)
    from fun _ hx => mem_sdiff.mpr ⟨l hx,(mem_sdiff.mp hx).2⟩)).trans (o.frame g m).dense⟩
end Moon

end

/-! ## Outer.Force -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.GallaiForest
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D E H J L Q R S T : Finset V} {v w x y z p h : V} {k : ℕ}

open BK9.Hyper
theorem Setting.force (g : Setting G Q) (out : E ⊆ Qᶜ)
    (sol : Sol (edgeFam G E) Q (anchors G E) 5) {U : Finset V} (u : U ⊆ Q) (n : U.card ≤ 2) :
    ∃ S ⊆ Q, U ⊆ S ∧ S.card = 5 ∧ ColOn G (E ∪ S) 5 := by
  induction U using Finset.induction_on with
  | empty =>
    obtain ⟨S,s,k,c⟩ := sol.glue (disjoint_left.mpr fun _ e => mem_compl.mp (out e))
    exact ⟨S,s,empty_subset _,k,c⟩
  | @insert y U ny ih =>
    rw [card_insert_of_notMem ny] at n
    obtain ⟨q,t⟩ := insert_subset_iff.mp u
    obtain ⟨S,s,r,k,c⟩ := ih t (by omega)
    by_cases ys : y ∈ S
    · exact ⟨S,s,insert_subset ys r,k,c⟩
    obtain ⟨f,b,p⟩ := c
    have inj : Set.InjOn f ↑(S \ U) := by
      intro x hx z hz e
      have l := (mem_sdiff.mp hx).1
      have m := (mem_sdiff.mp hz).1
      exact by_contra fun ne => p _ (mem_union_right _ l) _ (mem_union_right _ m)
        (g.clique _ (s l) _ (s m) ne) e
    have lt : ((anchors G E y).image f).card < ((S \ U).image f).card := by
      rw [card_image_of_injOn inj,card_sdiff_of_subset r]
      exact lt_of_le_of_lt (card_image_le.trans ((g.rows out).size y q)) (by omega)
    obtain ⟨_,hx,free⟩ := exists_mem_notMem_of_card_lt_card lt
    obtain ⟨x,hmm,rfl⟩ := mem_image.mp hx
    obtain ⟨xs,xu⟩ := mem_sdiff.mp hmm
    have nx : x ∉ E := fun h => mem_compl.mp (out h) (s xs)
    refine ⟨insert y (S.erase x),insert_subset q ((erase_subset _ _).trans s),
      insert_subset (mem_insert_self _ _) (fun z hz =>
        mem_insert_of_mem (mem_erase.mpr ⟨by grind,r hz⟩)),?_,?_⟩
    · rw [card_insert_of_notMem (by simp [ys]),card_erase_of_mem xs,k]
    rw [show E ∪ insert y (S.erase x) = insert y ((E ∪ S).erase x) by ext; simp; grind]
    apply recolor b p (mem_union_right _ xs)
    intro v hv a eq
    rcases mem_union.mp hv with ve|vs
    · exact (free (mem_image.mpr ⟨v,mem_anchors.mpr ⟨ve,a⟩,eq⟩)).elim
    exact by_contra fun ne => p _ (mem_union_right _ vs) _ (mem_union_right _ xs)
      (g.clique _ (s vs) _ (s xs) ne) eq

theorem Setting.degree_eq (g : Setting G Q) (ve : v ∈ E) (out : E ⊆ Qᶜ)
    (s : S ⊆ Q) (a : anchors G Q v ⊆ S) :
    deg (edgeFam G E) Q (anchors G E) v = degIn G (E ∪ S) v := by
  rw [deg,degIn_union (disjoint_left.mpr fun _ e m => mem_compl.mp (out e) (s m)),hdeg_edgeFam ve]
  have eq : anchors G S v = anchors G Q v := Subset.antisymm
    (filter_subset_filter _ s) (fun _ h => mem_anchors.mpr ⟨a h,(mem_anchors.mp h).2⟩)
  have iff : v ∈ Q.biUnion (anchors G E) ↔ (anchors G Q v).Nonempty := by
    constructor
    · intro m
      obtain ⟨i,q,h⟩ := mem_biUnion.mp m
      exact ⟨i,mem_anchors.mpr ⟨q,(mem_anchors.mp h).2.symm⟩⟩
    rintro ⟨i,m⟩
    obtain ⟨q,h⟩ := mem_anchors.mp m
    exact mem_biUnion.mpr ⟨i,q,mem_anchors.mpr ⟨ve,h.symm⟩⟩
  have l : (anchors G Q v).card ≤ 1 := g.min.childMinimal.degIn_eight_le_one Q g.eight v
    (mem_compl.mp (out ve))
  rw [degIn,degIn,eq]
  split
  · rename_i m
    have := card_pos.mpr (iff.mp m)
    omega
  rename_i m
  have : ¬ 0 < (anchors G Q v).card := fun z => m (iff.mpr (card_pos.mp z))
  omega
end Moon

end

/-! ## Outer.Energy -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.GallaiForest
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D E H J L Q R S T : Finset V} {v w x y z p h : V} {k : ℕ}

open BK9.Hyper
theorem Setting.energy (g : Setting G Q) (out : E ⊆ Qᶜ) (s : S ⊆ Q) (t : T ⊆ Q)
    (n : S.card = T.card)
    (same : ∀ x ∈ S \ T, ∀ y ∈ T \ S, degIn G E x = degIn G E y) :
    e2 G (E ∪ S) = e2 G (E ∪ T) := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    by_cases le : S ⊆ T
    · rw [eq_of_subset_of_card_le le n.ge]
    obtain ⟨x,m,l⟩ := not_subset.mp le
    obtain ⟨y,u,v⟩ := not_subset.mp (show ¬ T ⊆ S from
      fun h => le (eq_of_subset_of_card_le h n.le).ge)
    have sub : S.erase x ⊆ Q := (erase_subset _ _).trans s
    have sub' : T.erase y ⊆ Q := (erase_subset _ _).trans t
    have len : (S.erase x).card = (T.erase y).card := by rw [card_erase_of_mem m,card_erase_of_mem u,n]
    have eq := ih _ (erase_ssubset m) sub sub' len (by
      intro a h b k
      simp only [mem_sdiff,mem_erase] at h k
      exact same a (by simp; grind) b (by simp; grind))
    have add {W : Finset V} {z} (b : W ⊆ Q) (w : z ∈ W) :
        e2 G (E ∪ W) = e2 G (E ∪ W.erase z) + 2 * ((W.erase z).card + degIn G E z) := by
      have zn : z ∉ E := fun h => mem_compl.mp (out h) (b w)
      have notm : z ∉ E ∪ W.erase z := by simp [zn]
      have er : (E ∪ W.erase z) \ Q = E := by
        ext a
        have f : a ∈ E → a ∉ Q := fun e => mem_compl.mp (out e)
        have p : a ∈ W → a ∈ Q := fun h => b h
        simp; grind
      have it : (E ∪ W.erase z) ∩ Q = W.erase z := by
        ext a
        have f : a ∈ E → a ∉ Q := fun e => mem_compl.mp (out e)
        have p : a ∈ W → a ∈ Q := fun h => b h
        simp; grind
      conv_lhs => rw [show E ∪ W = insert z (E ∪ W.erase z) by ext; simp; grind]
      rw [e2_insert notm,g.row_enter (b w) notm,it,er]
    rw [add s m,add t u,eq,len,same _ (mem_sdiff.mpr ⟨m,l⟩) _ (mem_sdiff.mpr ⟨u,v⟩)]

structure Layout (G : SimpleGraph V) [DecidableRel G.Adj] (Q E B S : Finset V) : Prop where
  g : Setting G Q
  out : E ⊆ Qᶜ
  outB : B ⊆ Qᶜ
  dis : Disjoint E B
  union : E ∪ B ∪ Q = univ
  colour : ColOn G B 3
  sub : S ⊆ Q
  size : S.card = 5
  sparse : Q \ Full G Q E ⊆ S

theorem Layout.avoid (a : Layout G Q E B S) (i) (m : i ∈ Q \ S) :
    degIn G E i = 2 ∧ degIn G B i = 0 := by
  obtain ⟨q,l⟩ := mem_sdiff.mp m
  have e : i ∈ Full G Q E := by_contra fun h => l (a.sparse (mem_sdiff.mpr ⟨q,h⟩))
  have d := (mem_filter.mp e).2
  have z := a.g.full_zero q a.out d a.dis
  have b : B \ Q = B := by
    ext x; exact ⟨fun h => (mem_sdiff.mp h).1,fun h => mem_sdiff.mpr ⟨h,mem_compl.mp (a.outB h)⟩⟩
  exact ⟨d,b ▸ z⟩

theorem Layout.split (a : Layout G Q E B S) :
    (E ∪ S) ∪ (B ∪ (Q \ S)) = univ ∧ Disjoint (E ∪ S) (B ∪ (Q \ S)) ∧ ColOn G (B ∪ (Q \ S)) 3 := by
  have sz : (Q \ S).card = 3 := by rw [card_sdiff_of_subset a.sub,a.g.eight.card_eq,a.size]
  refine ⟨?_,disjoint_left.mpr ?_,colOn_union_of_no_edges a.colour (colOn_of_card_le sz.le) ?_⟩
  · rw [← a.union]
    ext x
    have s : x ∈ S → x ∈ Q := fun m => a.sub m
    simp; grind
  · intro x m l
    have e : x ∈ E → x ∉ Q := fun u => mem_compl.mp (a.out u)
    have b : x ∈ B → x ∉ Q := fun u => mem_compl.mp (a.outB u)
    have f : x ∈ E → x ∉ B := fun u => disjoint_left.mp a.dis u
    have s : x ∈ S → x ∈ Q := fun u => a.sub u
    simp at m l; grind
  intro u m i l _ e
  have z := (a.avoid _ l).2
  have b : 0 < degIn G B i := card_pos.mpr ⟨u,mem_anchors.mpr ⟨m,e.symm⟩⟩
  omega
end Moon

end

/-! ## Outer.Restore -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.GallaiForest
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D E H J L Q R S T : Finset V} {v w x y z p h : V} {k : ℕ}

open BK9.Hyper
theorem Layout.same (a : Layout G Q E B S) (t : Layout G Q E B T) :
    cost G (E ∪ S) (B ∪ (Q \ S)) = cost G (E ∪ T) (B ∪ (Q \ T)) := by
  have n := a.size.trans t.size.symm
  have left := a.g.energy a.out a.sub t.sub n (by
    intro x hx y hy
    obtain ⟨m,l⟩ := mem_sdiff.mp hx
    obtain ⟨p,q⟩ := mem_sdiff.mp hy
    exact (t.avoid _ (mem_sdiff.mpr ⟨a.sub m,l⟩)).1.trans
      (a.avoid _ (mem_sdiff.mpr ⟨t.sub p,q⟩)).1.symm)
  have k : (Q \ S).card = (Q \ T).card := by
    rw [card_sdiff_of_subset a.sub,card_sdiff_of_subset t.sub,n]
  have right := a.g.energy a.outB sdiff_subset sdiff_subset k (by
    intro x hx y hy
    exact (a.avoid _ (mem_sdiff.mp hx).1).2.trans (t.avoid _ (mem_sdiff.mp hy).1).2.symm)
  have card (U) (s : U ⊆ Q) : (E ∪ U).card = E.card + U.card :=
    card_union_of_disjoint (disjoint_left.mpr fun _ h l => mem_compl.mp (a.out h) (s l))
  rw [cost,cost,left,right,card S a.sub,card T t.sub,n]

theorem Opt.layout (o : Opt G Q h A R) (g : Setting G Q) (m : Paired G (Live G Q (R \ Q))) :
    Layout G Q (insert h A \ Q) (R \ Q) (A ∩ Q) ∧
    (insert h A \ Q) ∪ (A ∩ Q) = insert h A ∧ (R \ Q) ∪ (Q \ (A ∩ Q)) = R := by
  have d : Disjoint (insert h A) R :=
    disjoint_left.mpr fun _ x y => (mem_insert.mp x).elim
      (by rintro rfl; exact o.f.notMem_right y) (fun l => disjoint_left.mp o.f.2.2.1 l y)
  refine ⟨⟨g,by simp,by simp,d.mono sdiff_subset sdiff_subset,?_,
    o.f.2.2.2.2.mono sdiff_subset,inter_subset_right,(o.sizes g).1,(o.sparse g m).1⟩,?_,?_⟩
  · ext x
    have u : x ∈ insert h A ∪ R := by rw [o.f.insert_left_union]; exact mem_univ _
    simp at u ⊢; grind
  · rw [← o.parts.2]; ext; simp
  ext x
  have l : x ∈ Q → x ∈ A ∩ Q ∪ R ∩ Q := fun h => o.partition h
  have z : x ∈ A → x ∉ R := fun h => disjoint_left.mp o.f.2.2.1 h
  simp at l ⊢; grind

theorem Opt.restore (o : Opt G Q h A R) (g : Setting G Q)
    (m : Paired G (Live G Q (R \ Q))) (ve : v ∈ insert h A \ Q)
    (a : Layout G Q (insert h A \ Q) (R \ Q) S)
    (c : ColOn G (((insert h A \ Q) ∪ S).erase v) 5) :
    degIn G ((insert h A \ Q) ∪ S) v ≤ 6 ∧
    (degIn G ((insert h A \ Q) ∪ S) v = 6 → Live G Q (R \ Q) v) := by
  let J := (insert h A \ Q) ∪ S
  let D := (R \ Q) ∪ (Q \ S)
  have vj : v ∈ J := mem_union_left _ ve
  have vn := (mem_sdiff.mp ve).2
  obtain ⟨u,d,r⟩ := a.split
  have f : Feasible G univ v (J.erase v) D := by
    refine ⟨mem_univ _,?_,d.mono_left (erase_subset _ _),c,r⟩
    change J ∪ D = univ at u
    have l : v ∉ D := disjoint_left.mp d vj
    rw [← u]; ext; simp; grind
  have le := o.best v _ _ f vn
  have eq : cost G J D = cost G (insert h A) R := by
    obtain ⟨b,l,t⟩ := o.layout g m
    have e := a.same b
    rwa [l,t] at e
  have diff : cost G (J.erase v) D + 2 * (degIn G J v : ℤ) = cost G A R + 12 := by
    have p := e2_erase (G := G) vj
    have q := e2_insert (G := G) o.f.notMem_left
    rw [o.left_six g] at q
    unfold cost at eq ⊢
    rw [card_insert_of_notMem o.f.notMem_left] at eq
    have := card_erase_add_one vj
    omega
  change degIn G J v ≤ 6 ∧ (degIn G J v = 6 → _)
  refine ⟨by omega,fun e => ⟨_,_,⟨f,vn,?_⟩,?_⟩⟩
  · intro z X Y b t
    exact le_trans (by omega : cost G (J.erase v) D ≤ cost G A R) (o.best _ _ _ b t)
  ext; simp [D]; grind
end Moon

end

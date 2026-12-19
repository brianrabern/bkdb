import Seven.Reduction

/-! The five-colour theorem uses distinct hyperedges. The reduction uses its graph case. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E F : Finset (Finset V)} {x y z w : V}

def Two (E : Finset (Finset V)) (S : Finset V) (v : V) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ OAdj E v x ∧ OAdj E v y

def Triangle (E : Finset (Finset V)) (S : Finset V) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, OAdj E x y ∧ OAdj E x z ∧ OAdj E y z

structure Chain (E : Finset (Finset V)) : Prop where
  two : ∀ {p x y z}, High E p → High E x → High E y → High E z →
    OAdj E p x → OAdj E p y → OAdj E p z → x ≠ y → x ≠ z → y ≠ z → False
  fan : ∀ {x y z w}, High E x → High E y → High E z →
    OAdj E x y → OAdj E x z → OAdj E y z →
    OAdj E w x → OAdj E w y → OAdj E w z → False
  cycles : ∀ S : Finset V, S.Nonempty → (∀ x ∈ S, High E x) →
    (∀ x ∈ S, Two E S x) → Triangle E S

structure Bound (E : Finset (Finset V)) : Prop where
  wf : WF E
  ncol : ¬ HCol E 5
  exR : ∃ v, Rem E 5 v
  deg6 : ∀ v, Rem E 5 v → hdeg E v ≤ 6

structure Hyp (E : Finset (Finset V)) : Prop extends Bound E where
  chain : Chain E

def Ind (E : Finset (Finset V)) : Prop :=
  ∀ F : Finset (Finset V), (verts F).card < (verts E).card → Hyp F → HasK6 F

def Five : Prop := ∀ (V : Type) [DecidableEq V] [Fintype V] (E : Finset (Finset V)),
  Hyp E → HasK6 E

theorem Chain.transfer (k : Chain E) (hi : ∀ x, High F x → High E x)
    (edge : ∀ x y, High F x → High F y → OAdj F x y → OAdj E x y)
    (fan : ∀ x y z w, High F x → High F y → High F z →
     OAdj F x y → OAdj F x z → OAdj F y z →
     OAdj F w x → OAdj F w y → OAdj F w z → False) : Chain F := by
  refine ⟨?_,fun h i j => fan _ _ _ _ h i j,?_⟩
  · intro p x y z hp hx hy hz a b c
    exact k.two (hi _ hp) (hi _ hx) (hi _ hy) (hi _ hz)
      (edge _ _ hp hx a) (edge _ _ hp hy b) (edge _ _ hp hz c)
  · intro S n h u
    have l : ∀ x ∈ S, Two E S x := by
      intro x hx
      obtain ⟨y,hy,z,hz,ne,xy,xz⟩ := u x hx
      exact ⟨y,hy,z,hz,ne,edge _ _ (h x hx) (h y hy) xy,edge _ _ (h x hx) (h z hz) xz⟩
    have back : ∀ x ∈ S, ∀ y ∈ S, OAdj E x y → OAdj F x y := by
      intro x hx y hy xy
      obtain ⟨p,hp,q,hq,ne,a,b⟩ := u x hx
      by_cases e : p = y
      · exact e ▸ a
      by_cases d : q = y
      · exact d ▸ b
      have m := h x hx
      exact False.elim (k.two (hi _ m) (hi _ (h p hp)) (hi _ (h q hq)) (hi _ (h y hy))
        (edge _ _ m (h p hp) a) (edge _ _ m (h q hq) b) xy ne e d)
    obtain ⟨x,hx,y,hy,z,hz,p,q,r⟩ := k.cycles S n (fun _ v => hi _ (h _ v)) l
    exact ⟨x,hx,y,hy,z,hz,back _ hx _ hy p,back _ hx _ hz q,back _ hy _ hz r⟩

theorem Chain.mono (k : Chain E) (hi : ∀ x, High F x → High E x)
    (e : ∀ x y, High F x → OAdj F x y → OAdj E x y) : Chain F := by
  refine k.transfer hi (fun x y h _ => e x y h) ?_
  intro x y z w a b c p q r s t u
  exact k.fan (hi _ a) (hi _ b) (hi _ c) (e _ _ a p) (e _ _ a q) (e _ _ b r)
    (e _ _ a s.symm).symm (e _ _ b t.symm).symm (e _ _ c u.symm).symm

end BK9.Branch

/-! Transport ordinary adjacency and degree-six removability across the
edge-family encoding in BK9.lean. -/
open Finset
namespace BK9.Branch
open Hyper Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L : Finset V}

theorem edge_chain (k : Kernel G J L) (s : Shape G L (highs G L)) :
    Chain (edgeFam G L) := by
  have hi : ∀ v, High (edgeFam G L) v → v ∈ highs G L := by
    intro v h
    obtain ⟨d,r⟩ := (rem_edgeFam_iff k.bad).mp h.1
    exact mem_highs.mpr ⟨d,r,(hdeg_edgeFam d).symm.trans h.2⟩
  constructor
  · intro p x y z hp hx hy hz a b c i j l
    have m : ({x,y,z} : Finset V) ⊆ anchors G (highs G L) p := by
      exact insert_subset (mem_anchors.mpr ⟨hi _ hx,(oadj_edgeFam_iff.mp a).2.2⟩)
        (insert_subset (mem_anchors.mpr ⟨hi _ hy,(oadj_edgeFam_iff.mp b).2.2⟩)
        (singleton_subset_iff.mpr (mem_anchors.mpr ⟨hi _ hz,(oadj_edgeFam_iff.mp c).2.2⟩)))
    have h := (card_le_card m).trans (s.degree _ (hi _ hp))
    rw [card_insert_of_notMem (by simp [i,j]),card_pair l] at h
    contradiction
  · intro x y z w hx hy hz a b c d e f
    have t : G.IsNClique 3 {x,y,z} := by
      have q : G.IsNClique 1 {z} := ⟨by simp,card_singleton _⟩
      have r := q.insert (fun v hv => show G.Adj y v from
        (mem_singleton.mp hv) ▸ (oadj_edgeFam_iff.mp c).2.2)
      apply r.insert
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact (oadj_edgeFam_iff.mp a).2.2
      exact (oadj_edgeFam_iff.mp b).2.2
    apply s.apart _ (insert_subset (hi _ hx)
      (insert_subset (hi _ hy) (singleton_subset_iff.mpr (hi _ hz)))) t w
      (oadj_edgeFam_iff.mp d).1
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact (oadj_edgeFam_iff.mp d).2.2
    · exact (oadj_edgeFam_iff.mp e).2.2
    exact (oadj_edgeFam_iff.mp f).2.2
  · intro S n u two
    have sub : S ⊆ highs G L := fun _ h => hi _ (u _ h)
    obtain ⟨Q,v,q⟩ := s.cycles S sub n (by
      intro x hx
      obtain ⟨y,hy,z,hz,i,b,c⟩ := two x hx
      have t : {y,z} ⊆ anchors G S x := insert_subset (mem_anchors.mpr
        ⟨hy,(oadj_edgeFam_iff.mp b).2.2⟩) (singleton_subset_iff.mpr (mem_anchors.mpr
        ⟨hz,(oadj_edgeFam_iff.mp c).2.2⟩))
      exact (card_pair i) ▸ card_le_card t)
    have e (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) (ne : x ≠ y) : OAdj (edgeFam G L) x y :=
      oadj_edgeFam_iff.mpr ⟨(mem_highs.mp (sub (v hx))).1,(mem_highs.mp (sub (v hy))).1,
        q.isClique hx hy ne⟩
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp (by rw [q.card_eq]; decide : 2 < Q.card)
    exact ⟨x,v hx,y,v hy,z,v hz,e _ hx _ hy xy,e _ hx _ hz xz,e _ hy _ hz yz⟩

theorem nested_of_five (h : Five) : Nested := by
  intro V _ _ G _ J L k s
  obtain ⟨x,r⟩ := k.hole
  have m : Hyp (edgeFam G L) := by
    refine ⟨⟨wf_edgeFam _,fun hc => k.bad (colOn_of_hcol_edgeFam hc),
      ⟨x,(rem_edgeFam_iff k.bad).mpr (mem_removable.mp (k.restrict r))⟩,?_⟩,edge_chain k s⟩
    intro v hv
    have u := ((rem_edgeFam_iff k.bad).mp hv).1
    rw [hdeg_edgeFam u]
    exact k.high u
  obtain ⟨Q,q,c⟩ := h V _ m
  obtain ⟨sub,a⟩ := isNClique_of_oclique_edgeFam q c
  exact k.free Q (sub.trans k.sub) a

theorem reduction_of_five (h : Five) : Reduction := reduction_of_nested (nested_of_five h)

end BK9.Branch

/-! Adapted from BK9/Contacts.lean. A five-set in
which the three lows are universal allows a missing edge at the two highs. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

theorem rem_deg (hM : Hyp E) {u : V} (hr : Rem E 5 u) : hdeg E u = 5 ∨ hdeg E u = 6 := by
  have h1 := le_hdeg_of_rem hM.wf hM.ncol hr
  have h2 := hM.deg6 u hr
  omega

/-- Five-set, or the larger clique in an induction step. -/
structure Patch (E : Finset (Finset V)) (Q : Finset V) : Prop where
  few : (Q.filter fun u => hdeg E u = 6).card ≤ 2
  full : ∀ u ∈ Q, hdeg E u = 5 → ∀ v ∈ Q, u ≠ v → ({u,v} : Finset V) ∈ E

theorem Hyp.patch (hM : Hyp E) {Q : Finset V} (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) (sz : 4 ≤ Q.card) : Patch E Q := by
  refine ⟨?_,fun u hu _ => hQ u hu⟩
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp h
  simp only [mem_filter] at ha hb hc
  obtain ⟨w,hw,ne⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a,b,c}) (t := Q) (lt_of_le_of_lt card_le_three sz)
  simp only [mem_insert,mem_singleton,not_or] at ne
  have ed (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) (n : x ≠ y) : OAdj E x y :=
    ⟨n,hQ x hx y hy n⟩
  exact hM.chain.fan (x := a) (y := b) (z := c) (w := w) ⟨hQr a ha.1,ha.2⟩
    ⟨hQr b hb.1,hb.2⟩ ⟨hQr c hc.1,hc.2⟩ (ed _ ha.1 _ hb.1 ab) (ed _ ha.1 _ hc.1 ac)
    (ed _ hb.1 _ hc.1 bc) (ed _ hw _ ha.1 ne.1) (ed _ hw _ hb.1 ne.2.1) (ed _ hw _ hc.1 ne.2.2)

/-- Three vertices of the clique include one of degree five. -/
theorem clique_low_of_card (hM : Hyp E) {Q : Finset V} (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {K' : Finset V} (hK : K' ⊆ Q) (h3 : 3 ≤ K'.card) :
    ∃ u ∈ K', hdeg E u = 5 := by
  by_contra hno
  have hsub : K' ⊆ Q.filter fun u => hdeg E u = 6 := by
    intro u hu
    refine mem_filter.mpr ⟨hK hu, (rem_deg hM (hQr u (hK hu))).resolve_left fun h5 => ?_⟩
    exact hno ⟨u, hu, h5⟩
  have h1 := card_le_card hsub
  have h2 := hQ.few
  omega

/-- `Q` has at least three vertices of degree five. -/
theorem clique_three_low (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : 3 ≤ (Q.filter fun u => hdeg E u = 5).card := by
  have h1 := hQ.few
  have h2 : (Q.filter fun u => ¬ hdeg E u = 5) ⊆ Q.filter fun u => hdeg E u = 6 := by
    intro u hu
    obtain ⟨huQ, hu5⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨huQ, (rem_deg hM (hQr u huQ)).resolve_left hu5⟩
  have h3 := card_le_card h2
  have h4 := card_filter_add_card_filter_not (s := Q) (fun u => hdeg E u = 5)
  omega

theorem rest_card {Q : Finset V} {u : V} (hu : u ∈ Q)
    (full : ∀ v ∈ Q, u ≠ v → ({u,v} : Finset V) ∈ E) :
    (qrest E Q u).card + Q.card = hdeg E u + 1 := by
  have hsub : qpairs Q u ⊆ E.filter fun e => u ∈ e := by
    intro g hg
    obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp hg
    exact mem_filter.mpr ⟨full u' hu' hne.symm, by simp⟩
  have h1 := card_sdiff_add_card_eq_card hsub
  have h2 := qpairs_card (Q := Q) hu
  unfold qrest hdeg
  omega

theorem patch_blocked (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E)
    (c : V → ℕ) {u : V} (hu : u ∈ Q) :
    2 ≤ (range 5 \ blockedAt E₁ Q c u).card ∧
      (hdeg E u = 5 → 4 ≤ (range 5 \ blockedAt E₁ Q c u).card) := by
  have hsub : blockedAt E₁ Q c u ⊆ range 5 := fun d hd => mem_range.mpr (mem_blockedAt.mp hd).1
  have l := card_sdiff_add_card_eq_card hsub
  rw [card_range] at l
  have bound (S : Finset V) (s : S ⊆ Q) (m : u ∈ S)
      (full : ∀ v ∈ S, u ≠ v → ({u,v} : Finset V) ∈ E) :
      (blockedAt E₁ Q c u).card + S.card ≤ hdeg E u + 1 := by
    have hsub : blockedAt E₁ Q c u ⊆
        ((E₁.filter fun e => e ∩ Q = {u}).image fun e => c (pick u e)) := by
      intro d hd
      obtain ⟨-, e, he, heQ, hall⟩ := mem_blockedAt.mp hd
      obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e (h₁ he)) (mem_of_inter_eq heQ)
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, heQ⟩, hall _ hp1 hp2⟩
    have hsub2 : (E₁.filter fun e => e ∩ Q = {u}) ⊆ qrest E S u := by
      intro e he
      obtain ⟨he, heQ⟩ := mem_filter.mp he
      refine mem_qrest_of_inter (h₁ he) ?_
      have t : e ∩ S ⊆ e ∩ Q := inter_subset_inter Subset.rfl s
      rw [heQ] at t
      exact Subset.antisymm t (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_of_inter_eq heQ,m⟩))
    have h1 := card_le_card hsub
    have h2 : ((E₁.filter fun e => e ∩ Q = {u}).image fun e => c (pick u e)).card
        ≤ (E₁.filter fun e => e ∩ Q = {u}).card := card_image_le
    have h3 := card_le_card hsub2
    have h4 := rest_card m full
    omega
  by_cases d : hdeg E u = 5
  · have := bound Q Subset.rfl hu (hQ.full u hu d)
    omega
  let A := Q.filter fun v => hdeg E v = 5
  have sz : 3 ≤ A.card := clique_three_low hM hQc hQ hQr
  have n : u ∉ A := by simp [A,d]
  have k := bound (insert u A) (insert_subset hu (filter_subset ..)) (mem_insert_self ..) (by
    intro v hv ne
    obtain ⟨a,b⟩ := mem_filter.mp ((mem_insert.mp hv).resolve_left ne.symm)
    rw [pair_comm]
    exact hQ.full v a b u hu ne.symm)
  rw [card_insert_of_notMem n] at k
  have := hM.deg6 u (hQr u hu)
  omega

/-! ### Extension over the clique -/

/-- **Extension over the clique.**  Let `E₁ ⊆ E` and let `c` be a 5-colouring of the edges of
`E₁` that avoid `Q`.  If no colour is blocked at every vertex of `Q`, then `E₁` is 5-colourable. -/
theorem clique_extend (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E) {c : V → ℕ}
    (hc1 : ∀ v, c v < 5) (hc2 : ∀ e ∈ E₁, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b)
    (hno : ¬ ∃ d, d < 5 ∧ ∀ u ∈ Q, ∃ e ∈ E₁, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d) :
    HCol E₁ 5 := by
  -- Hall's condition
  have hall : ∀ K' ⊆ Q, K'.card ≤ (K'.biUnion fun u => range 5 \ blockedAt E₁ Q c u).card := by
    intro K' hK
    have hle := card_le_card hK
    rw [hQc] at hle
    have hone : ∀ u ∈ K', (range 5 \ blockedAt E₁ Q c u).card
        ≤ (K'.biUnion fun u => range 5 \ blockedAt E₁ Q c u).card := fun u hu =>
      card_le_card (subset_biUnion_of_mem (fun u => range 5 \ blockedAt E₁ Q c u) hu)
    rcases Nat.lt_or_ge K'.card 5 with h5 | h5
    · rcases K'.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
      · simp
      · by_cases h3 : K'.card ≤ 2
        · have := hone u hu
          have := (patch_blocked hM hQc hQ hQr h₁ c (hK hu)).1
          have := hM.deg6 u (hQr u (hK hu))
          omega
        · obtain ⟨w, hw, hw5⟩ := clique_low_of_card hM hQ hQr hK (by omega)
          have := hone w hw
          have := (patch_blocked hM hQc hQ hQr h₁ c (hK hw)).2 hw5
          omega
    · have hKQ : K' = Q := eq_of_subset_of_card_le hK (by omega)
      rw [hKQ, hQc]
      have hsub : range 5 ⊆ Q.biUnion fun u => range 5 \ blockedAt E₁ Q c u := by
        intro d hd
        by_contra hnot
        refine hno ⟨d, mem_range.mp hd, fun u hu => ?_⟩
        by_contra hnb
        exact hnot (mem_biUnion.mpr ⟨u, hu, mem_sdiff.mpr ⟨hd, fun hb =>
          hnb (mem_blockedAt.mp hb).2⟩⟩)
      have := card_le_card hsub
      rw [card_range] at this
      exact this
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ u ∈ Q, γ u < 5 ∧ γ u ∉ blockedAt E₁ Q c u := by
    intro u hu
    have := hγ1 u hu
    simp only [mem_sdiff, mem_range] at this
    exact this
  refine ⟨fun v => if v ∈ Q then γ v else c v, fun v => ?_, fun e he => ?_⟩
  · by_cases hv : v ∈ Q
    · simp only [hv, ite_true]
      exact (hγ v hv).1
    · simp only [hv, ite_false]
      exact hc1 v
  · by_cases hd : Disjoint e Q
    · obtain ⟨a, ha, b, hb, hab⟩ := hc2 e he hd
      refine ⟨a, ha, b, hb, ?_⟩
      have haQ : a ∉ Q := fun h => disjoint_left.mp hd ha h
      have hbQ : b ∉ Q := fun h => disjoint_left.mp hd hb h
      simp only [haQ, hbQ, ite_false]
      exact hab
    · obtain ⟨u, hue, huQ⟩ := not_disjoint_iff.mp hd
      by_cases h2 : ∃ u' ∈ e, u' ∈ Q ∧ u' ≠ u
      · -- two clique vertices in the edge
        obtain ⟨u', hu'e, hu'Q, hne⟩ := h2
        refine ⟨u', hu'e, u, hue, ?_⟩
        simp only [hu'Q, huQ, ite_true]
        exact fun h => hne (hγ2 (mem_coe.mpr hu'Q) (mem_coe.mpr huQ) h)
      · -- the edge meets the clique only in `u`
        have h2' : ∀ x ∈ e, x ∈ Q → x = u := by
          intro x hx hxQ
          by_contra hxu
          exact h2 ⟨x, hx, hxQ, hxu⟩
        have heQ : e ∩ Q = {u} := by
          ext x
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hx, hxQ⟩
            exact h2' x hx hxQ
          · rintro rfl
            exact ⟨hue, huQ⟩
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e (h₁ he)) hue
        have hpQ : pick u e ∉ Q := fun h => hp2 (h2' _ hp1 h)
        by_cases hall' : ∀ s ∈ e, s ≠ u → c s = c (pick u e)
        · refine ⟨u, hue, pick u e, hp1, ?_⟩
          simp only [huQ, hpQ, ite_true, ite_false]
          intro h
          exact (hγ u huQ).2 (mem_blockedAt.mpr ⟨(hγ u huQ).1, e, he, heQ, fun s hs hsu =>
            (hall' s hs hsu).trans h.symm⟩)
        · have hex : ∃ s ∈ e, s ≠ u ∧ c s ≠ c (pick u e) := by
            by_contra hnex
            refine hall' fun s hs hsu => ?_
            by_contra hcs
            exact hnex ⟨s, hs, hsu, hcs⟩
          obtain ⟨s, hs, hsu, hcs⟩ := hex
          have hsQ : s ∉ Q := fun h => hsu (h2' s hs h)
          refine ⟨s, hs, pick u e, hp1, ?_⟩
          simp only [hsQ, hpQ, ite_false]
          exact hcs

/-- In every colouring of the edges avoiding `Q`, some colour is blocked at every vertex of `Q`. -/
theorem clique_blocked (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {c : V → ℕ} (hc1 : ∀ v, c v < 5)
    (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < 5 ∧ ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  by_contra hno
  exact hM.ncol (clique_extend hM hQc hQ hQr (Subset.refl E) hc1 hc2 hno)

/-- A 5-colouring of the edges avoiding `Q` exists. -/
theorem clique_exists_col (_hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5)
    (hQr : ∀ u ∈ Q, Rem E 5 u) :
    ∃ c : V → ℕ, (∀ v, c v < 5) ∧ ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b := by
  have hne : Q.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨u, hu⟩ := hne
  obtain ⟨c, hc1, hc2⟩ := hQr u hu
  exact ⟨c, hc1, fun e he hd => hc2 e (mem_del.mpr ⟨he, fun hue => disjoint_left.mp hd hue hu⟩)⟩

/-! ### The other edges at a clique vertex -/

/-- A vertex of `Q` of degree five lies in exactly one edge that is not a pair inside `Q`; that
edge meets `Q` only there. -/
theorem clique_low_edge (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {u : V} (hu : u ∈ Q) (hlow : hdeg E u = 5) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  have hcard := rest_card hu (hQ.full u hu hlow)
  have h1 : (qrest E Q u).card = 1 := by omega
  obtain ⟨e, he⟩ := card_eq_one.mp h1
  obtain ⟨c, hc1, hc2⟩ := clique_exists_col hM hQc hQr
  obtain ⟨d, -, hd⟩ := clique_blocked hM hQc hQ hQr hc1 hc2
  obtain ⟨e', he', heQ', -⟩ := hd u hu
  have hee : e' = e := by
    have := mem_qrest_of_inter he' heQ'
    rw [he, mem_singleton] at this
    exact this
  refine ⟨e', he', heQ', fun g hg hug => ?_⟩
  rcases qrest_or (Q := Q) hg hug with h | h
  · rw [he, mem_singleton] at h
    exact Or.inl (h.trans hee.symm)
  · exact Or.inr h
theorem tails_rem (hM : Hyp E) {Q : Finset V} (hQr : ∀ u ∈ Q, Rem E 5 u) {s : V}
    (hs : s ∈ tails E Q) : Rem E 5 s := by
  obtain ⟨u, hu, h5, e, he, hQ, hse, hsu⟩ := mem_tails.mp hs
  exact rem_of_edge hM.wf hM.ncol (hQr u hu) h5.le he (mem_of_inter_eq hQ) hse hsu

/-- An edge meeting `Q` only in the low vertex `u` is the edge of `clique_low_edge`. -/
theorem tails_of_low (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {u : V} (hu : u ∈ Q) (h5 : hdeg E u = 5) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ (e.erase u).Nonempty ∧ e.erase u ⊆ tails E Q ∧
      (∀ g ∈ E, g ∩ Q = {u} → g = e) ∧
      ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  obtain ⟨e, he, heQ, huniq⟩ := clique_low_edge hM hQc hQ hQr hu h5
  have hue := mem_of_inter_eq heQ
  refine ⟨e, he, heQ, ?_, ?_, ?_, huniq⟩
  · rw [← card_pos, card_erase_of_mem hue]
    have := hM.wf e he
    omega
  · intro s hs
    exact mem_tails.mpr ⟨u, hu, h5, e, he, heQ, (mem_erase.mp hs).2, (mem_erase.mp hs).1⟩
  · intro g hg hgQ
    rcases huniq g hg (mem_of_inter_eq hgQ) with h | ⟨u', hu', hne, rfl⟩
    · exact h
    · exfalso
      have : u' ∈ ({u, u'} : Finset V) ∩ Q := mem_inter.mpr ⟨by simp, hu'⟩
      rw [hgQ, mem_singleton] at this
      exact hne this

theorem tails_nonempty (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : (tails E Q).Nonempty := by
  have h3 := clique_three_low hM hQc hQ hQr
  obtain ⟨u, hu⟩ : (Q.filter fun u => hdeg E u = 5).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨huQ, h5⟩ := mem_filter.mp hu
  obtain ⟨e, -, -, ⟨s, hs⟩, hsub, -, -⟩ := tails_of_low hM hQc hQ hQr huQ h5
  exact ⟨s, hsub hs⟩

/-- In every 5-colouring of the edges avoiding `Q`, the tails have one colour, which is blocked
at every vertex of `Q`. -/
theorem tails_mono (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {c : V → ℕ} (hc1 : ∀ v, c v < 5)
    (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < 5 ∧ (∀ s ∈ tails E Q, c s = d) ∧
      ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  obtain ⟨d, hd, hall⟩ := clique_blocked hM hQc hQ hQr hc1 hc2
  refine ⟨d, hd, fun s hs => ?_, hall⟩
  obtain ⟨u, hu, h5, e, he, heQ, hse, hsu⟩ := mem_tails.mp hs
  obtain ⟨e', he', he'Q, hcol⟩ := hall u hu
  obtain ⟨e₀, -, -, -, -, key, -⟩ := tails_of_low hM hQc hQ hQr hu h5
  have h1 := key e he heQ
  have h2 := key e' he' he'Q
  rw [h1] at hse
  rw [h2] at hcol
  exact hcol s hse hsu

end BK9.Branch

/-! Reduction with at least two tails, adapted from BK9/Contacts.lean. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

theorem b1_wf (hM : Hyp E) {Q : Finset V} (h2 : 2 ≤ (tails E Q).card) : WF (b1_J E Q) := by
  intro e he
  rcases b1_mem_J.mp he with rfl | ⟨he, -⟩
  · exact h2
  · exact hM.wf e he

theorem b1_ncol (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : ¬ HCol (b1_J E Q) 5 := by
  rintro ⟨c, hc1, hc2⟩
  obtain ⟨d, -, hd, -⟩ := tails_mono hM hQc hQ hQr hc1
    (fun e he hdis => hc2 e (b1_mem_J.mpr (Or.inr ⟨he, hdis⟩)))
  obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (b1_mem_J.mpr (Or.inl rfl))
  exact hab ((hd a ha).trans (hd b hb).symm)

theorem b1_rem_tail (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {s : V} (hs : s ∈ tails E Q) : Rem (b1_J E Q) 5 s := by
  obtain ⟨c, hc1, hc2⟩ := clique_exists_col hM hQc hQr
  refine ⟨c, hc1, fun e he => ?_⟩
  obtain ⟨heJ, hse⟩ := mem_del.mp he
  rcases b1_mem_J.mp heJ with rfl | ⟨he, hdis⟩
  · exact absurd hs hse
  · exact hc2 e he hdis

/-! ### Step 4: lifting -/

/-- A vertex removable in `J` is removable in `E`. -/
theorem b1_lift (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {w : V} (hw : Rem (b1_J E Q) 5 w) : Rem E 5 w := by
  obtain ⟨c, hc1, hc2⟩ := hw
  refine clique_extend hM hQc hQ hQr (E₁ := del E w) (fun e he => (mem_del.mp he).1) hc1 ?_ ?_
  · intro e he hdis
    obtain ⟨heE, hwe⟩ := mem_del.mp he
    exact hc2 e (mem_del.mpr ⟨b1_mem_J.mpr (Or.inr ⟨heE, hdis⟩), hwe⟩)
  · rintro ⟨d, -, hd⟩
    have key : ∀ s ∈ tails E Q, c s = d ∧ s ≠ w := by
      intro s hs
      obtain ⟨u, hu, h5, e, he, heQ, hse, hsu⟩ := mem_tails.mp hs
      obtain ⟨e', he', he'Q, hcol⟩ := hd u hu
      obtain ⟨he'E, hwe'⟩ := mem_del.mp he'
      obtain ⟨e₀, -, -, -, -, uniq, -⟩ := tails_of_low hM hQc hQ hQr hu h5
      have h1 : e = e₀ := uniq e he heQ
      have h2 : e' = e₀ := uniq e' he'E he'Q
      have hse' : s ∈ e' := by
        rw [h2, ← h1]
        exact hse
      exact ⟨hcol s hse' hsu, fun h : s = w => hwe' (h ▸ hse')⟩
    have hwS : w ∉ tails E Q := fun h => (key w h).2 rfl
    obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (mem_del.mpr ⟨b1_mem_J.mpr (Or.inl rfl), hwS⟩)
    exact hab ((key a ha).1.trans (key b hb).1.symm)

theorem b1_pair_false (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {p q : V} (hS : tails E Q = {p, q})
    (hp : hdeg E p ≤ hdeg (b1_J E Q) p) (hq : hdeg E q ≤ hdeg (b1_J E Q) q) : False := by
  have h3 := clique_three_low hM hQc hQ hQr
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    two_lt_card_iff.mp (by omega : 2 < (Q.filter fun u => hdeg E u = 5).card)
  simp only [mem_filter] at ha hb hc
  have hedge : ∀ u ∈ Q, hdeg E u = 5 →
      (∃ e ∈ E, e ∩ Q = {u} ∧ p ∈ e) ∨ (∃ e ∈ E, e ∩ Q = {u} ∧ q ∈ e) := by
    intro u hu h5
    obtain ⟨e, he, heQ, ⟨s, hs⟩, hsub, -, -⟩ := tails_of_low hM hQc hQ hQr hu h5
    have hsS := hsub hs
    rw [hS, mem_insert, mem_singleton] at hsS
    have hse := (mem_erase.mp hs).2
    rcases hsS with h | h
    · exact Or.inl ⟨e, he, heQ, h ▸ hse⟩
    · exact Or.inr ⟨e, he, heQ, h ▸ hse⟩
  have hshare : ∀ x ∈ tails E Q, hdeg E x ≤ hdeg (b1_J E Q) x → ∀ u ∈ Q, ∀ u' ∈ Q, u ≠ u' →
      (∃ e ∈ E, e ∩ Q = {u} ∧ x ∈ e) → (∃ e ∈ E, e ∩ Q = {u'} ∧ x ∈ e) → False := by
    rintro x hx hx6 u hu u' hu' hne ⟨e, he, heQ, hxe⟩ ⟨e', he', heQ', hxe'⟩
    have hee : e ≠ e' := by
      rintro rfl
      rw [heQ] at heQ'
      exact hne (singleton_injective heQ')
    have h1 := b1_hdeg_two (Q := Q) he he' hee hxe hxe'
      (fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ) hu)
      (fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ') hu')
    have h2 := hM.deg6 x (tails_rem hM hQr hx)
    omega
  have hpS : p ∈ tails E Q := by
    rw [hS]
    simp
  have hqS : q ∈ tails E Q := by
    rw [hS]
    simp
  have Pp := hshare p hpS hp
  have Pq := hshare q hqS hq
  rcases hedge a ha.1 ha.2 with h1 | h1 <;> rcases hedge b hb.1 hb.2 with h2 | h2 <;>
    rcases hedge c hc.1 hc.2 with h3 | h3
  all_goals first
    | exact Pp a ha.1 b hb.1 hab h1 h2
    | exact Pp a ha.1 c hc.1 hac h1 h3
    | exact Pp b hb.1 c hc.1 hbc h2 h3
    | exact Pq a ha.1 b hb.1 hab h1 h2
    | exact Pq a ha.1 c hc.1 hac h1 h3
    | exact Pq b hb.1 c hc.1 hbc h2 h3

theorem b1_mhyp (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) (h2 : 2 ≤ (tails E Q).card) : Hyp (b1_J E Q) := by
  have lift6 : ∀ v, Rem (b1_J E Q) 5 v → hdeg (b1_J E Q) v = 6 →
      Rem E 5 v ∧ hdeg E v = 6 := by
    intro v hr h6
    have hr' := b1_lift hM hQc hQ hQr hr
    have h1 := hM.deg6 v hr'
    have h2 := b1_hdeg_le (E := E) (Q := Q) v
    exact ⟨hr', by omega⟩
  refine ⟨⟨b1_wf hM h2, b1_ncol hM hQc hQ hQr, ?_, ?_⟩, ?_⟩
  · obtain ⟨s, hs⟩ := tails_nonempty hM hQc hQ hQr
    exact ⟨s, b1_rem_tail hM hQc hQr hs⟩
  · intro v hr
    exact (b1_hdeg_le v).trans (hM.deg6 v (b1_lift hM hQc hQ hQr hr))
  · let J := b1_J E Q
    have hi (x : V) (h : High J x) : High E x := lift6 _ h.1 h.2
    have old (x y : V) (a : High J x) (b : High J y) (e : OAdj J x y) : OAdj E x y := by
      rcases b1_mem_J.mp e.2 with h | h
      · exact False.elim (b1_pair_false hM hQc hQ hQr h.symm
          ((hi x a).2.trans a.2.symm).le ((hi y b).2.trans b.2.symm).le)
      exact ⟨e.1,h.1⟩
    have chk (w x y z : V) (a : High J x) (b : High J y) (c : High J z)
        (xy : OAdj J x y) (xz : OAdj J x z) (yz : OAdj J y z)
        (wx : OAdj J w x) (wy : OAdj J w y) (wz : OAdj J w z) : OAdj E w x := by
      rcases b1_mem_J.mp wx.2 with s | s
      · have wr := tails_rem hM hQr (show w ∈ tails E Q by rw [← s]; simp)
        have wd := le_hdeg_of_rem (b1_wf hM h2) (b1_ncol hM hQc hQ hQr)
          (b1_rem_tail hM hQc hQr (show w ∈ tails E Q by rw [← s]; simp))
        have drop : ¬ hdeg E w ≤ hdeg J w := fun l =>
          b1_pair_false hM hQc hQ hQr s.symm l ((hi x a).2.trans a.2.symm).le
        have ub := hM.deg6 w wr
        have wh : High E w := ⟨wr,by unfold J at drop; omega⟩
        have t : OAdj E w y := by
          rcases b1_mem_J.mp wy.2 with u | u
          · exact False.elim (xy.1 (b2_pair_inj wx.1.symm (s.trans u.symm)))
          exact ⟨wy.1,u.1⟩
        exact False.elim (hM.chain.two (hi _ b) (hi _ a) (hi _ c) wh
          (old _ _ a b xy).symm (old _ _ b c yz) t.symm xz.1 wx.1.symm wz.1.symm)
      exact ⟨wx.1,s.1⟩
    apply hM.chain.transfer hi old
    intro x y z w a b c p q r s t u
    exact hM.chain.fan (hi _ a) (hi _ b) (hi _ c) (old _ _ a b p) (old _ _ a c q)
      (old _ _ b c r) (chk _ _ _ _ a b c p q r s t u)
      (chk _ _ _ _ b a c p.symm r q t s u) (chk _ _ _ _ c a b q.symm r.symm p u s t)

theorem b1_verts_lt (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) :
    (verts (b1_J E Q)).card < (verts E).card := by
  obtain ⟨u, hu, l⟩ := clique_low_of_card hM hQ hQr (Subset.refl _) (by omega)
  obtain ⟨u', hu', hne⟩ := exists_mem_ne (by omega : 1 < Q.card) u
  refine card_lt_card ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨e, he, hxe⟩ := mem_verts.mp hx
    rcases b1_mem_J.mp he with rfl | ⟨he, -⟩
    · obtain ⟨-, -, -, e, he, -, hxe', -⟩ := mem_tails.mp hxe
      exact mem_verts.mpr ⟨e, he, hxe'⟩
    · exact mem_verts.mpr ⟨e, he, hxe⟩
  · intro hsub
    have hmem : u ∈ verts (b1_J E Q) :=
      hsub (mem_verts.mpr ⟨{u, u'}, hQ.full u hu l u' hu' hne.symm, by simp⟩)
    obtain ⟨e, he, hue⟩ := mem_verts.mp hmem
    exact b1_notMem_of_mem_J he hu hue

/-! ### Step 9: the six-clique of `J` consists of removable vertices -/
theorem b1_all_rem {G : Finset (Finset V)} (hMG : Hyp G) {K : Finset V} (hKc : K.card = 6)
    (hK : OClique G K) {w : V} (hw : w ∈ K) (hr : Rem G 5 w) : ∀ x ∈ K, Rem G 5 x := by
  classical
  have hNc : (K.filter fun x => ¬ Rem G 5 x).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter] at ha hb
    by_contra hab
    have haw : a ≠ w := by
      rintro rfl
      exact ha.2 hr
    have hbw : b ≠ w := by
      rintro rfl
      exact hb.2 hr
    rcases b1_mates hMG.wf hKc hK hw hr (hMG.deg6 w hr) ha.1 hb.1 haw hbw hab with h | h
    · exact ha.2 h
    · exact hb.2 h
  have hsum := card_filter_add_card_filter_not (s := K) (fun x => Rem G 5 x)
  have hRK : (K.filter fun x => Rem G 5 x) ⊆ K := filter_subset _ _
  have hRcl : OClique G (K.filter fun x => Rem G 5 x) := fun u hu v hv huv =>
    hK u (hRK hu) v (hRK hv) huv
  have hRr : ∀ u ∈ K.filter fun x => Rem G 5 x, Rem G 5 u := fun u hu => (mem_filter.mp hu).2
  obtain ⟨r, hrR, hr5⟩ := clique_low_of_card hMG (hMG.patch hRcl hRr (by omega)) hRr (Subset.refl _) (by omega)
  intro x hx
  by_cases hxr : x = r
  · subst hxr
    exact hRr x hrR
  · exact rem_of_edge hMG.wf hMG.ncol (hRr r hrR) hr5.le (hK r (hRK hrR) x hx (Ne.symm hxr))
      (by simp) (by simp) hxr

/-! ### Step 10: colouring `E` -/

/-- Six removable vertices of `E`, every pair of which except `{w, z}` is an edge while `{w, z}`
is not, give a 5-colouring of `E`. -/
theorem b1_colour (hM : Hyp E) {K : Finset V} (hKc : K.card = 6) {w z : V} (hw : w ∈ K)
    (hz : z ∈ K) (hwz : w ≠ z) (hnE : ({w, z} : Finset V) ∉ E)
    (hpair : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ({u, v} : Finset V) ≠ {w, z} → ({u, v} : Finset V) ∈ E)
    (hKr : ∀ x ∈ K, Rem E 5 x) : HCol E 5 := by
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
  have hFr : ∀ f ∈ F, Rem E 5 f := fun f hf => hKr f ((hFmem f).mp hf).1
  have hdw := hM.deg6 w (hKr w hw)
  have hdz := hM.deg6 z (hKr z hz)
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
    have hcard := hM.wf g hgE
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
        have := hM.deg6 u (hFr u (hK' hu))
        omega
      · obtain ⟨x, hx, hx5⟩ := clique_low_of_card hM (hM.patch hFcl hFr (by omega)) hFr hK' (by omega)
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
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf g hg) hfg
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

/-! ### The theorem -/

/-- **Several exterior contacts.**  If `E` has no ordinary six-clique and the five-colour theorem holds
for all hypergraphs with fewer vertices, the tails of an all-removable five-clique form at most
one vertex. -/
theorem tails_card_le_one (hM : Hyp E) (hK6 : ¬ HasK6 E) (IH : Ind E) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : Patch E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) :
    (tails E Q).card ≤ 1 := by
  by_contra hcon
  have h2 : 2 ≤ (tails E Q).card := by omega
  have hMJ := b1_mhyp hM hQc hQ hQr h2
  obtain ⟨K, hKc, hK⟩ := IH (b1_J E Q) (b1_verts_lt hM hQc hQ hQr) hMJ
  by_cases h : ∃ u ∈ K, ∃ v ∈ K, u ≠ v ∧ ({u, v} : Finset V) = tails E Q
  · obtain ⟨w, hw, z, hz, hwz, hS⟩ := h
    have hother : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ({u, v} : Finset V) ≠ {w, z} →
        ({u, v} : Finset V) ∈ E := by
      intro u hu v hv huv hne
      rcases b1_mem_J.mp (hK u hu v hv huv) with h | h
      · exact absurd (h.trans hS.symm) hne
      · exact h.1
    have hnE : ({w, z} : Finset V) ∉ E := by
      intro hE
      refine hK6 ⟨K, hKc, fun u hu v hv huv => ?_⟩
      by_cases hne : ({u, v} : Finset V) = {w, z}
      · rw [hne]
        exact hE
      · exact hother u hu v hv huv hne
    have hwS : w ∈ tails E Q := by
      rw [← hS]
      simp
    have hKrJ := b1_all_rem hMJ hKc hK hw (b1_rem_tail hM hQc hQr hwS)
    have hKr : ∀ x ∈ K, Rem E 5 x := fun x hx => b1_lift hM hQc hQ hQr (hKrJ x hx)
    exact hM.ncol (b1_colour hM hKc hw hz hwz hnE hother hKr)
  · refine hK6 ⟨K, hKc, fun u hu v hv huv => ?_⟩
    rcases b1_mem_J.mp (hK u hu v hv huv) with h' | h'
    · exact absurd ⟨u, hu, v, hv, huv, h'⟩ h
    · exact h'.1

end BK9.Branch

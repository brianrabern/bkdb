import Seven.Minimum

/-! A non-removable member of the unique
six-clique forces all five other links into the largest retained set. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q O P J : Finset V} {X : Finset (Finset V)} {x y z r : V}

/-- A list extension in which each row of P has at most one prohibition. -/
theorem row_extension {c : V → ℕ} (hc : ∀ a ∈ O, c a < 5)
    (ha : ∀ a ∈ O, ∀ b ∈ O, G.Adj a b → c a ≠ c b)
    (size : P.card = 5) (cap : ∀ p ∈ P, degIn G O p ≤ 1)
    (spare : ∀ d ∈ range 5, ∃ p ∈ P, ∀ x ∈ anchors G O p, c x ≠ d) :
    ColOn G (P ∪ O) 5 := by
  let L := fun p => range 5 \ (anchors G O p).image c
  have hall : ∀ T ⊆ P, T.card ≤ (T.biUnion L).card := by
    intro T ht
    rcases T.eq_empty_or_nonempty with rfl|hne
    · simp
    by_cases eq : T = P
    · subst T
      rw [size,← card_range 5]
      apply card_le_card
      intro d hd
      obtain ⟨p,hp,h⟩ := spare d hd
      refine mem_biUnion.mpr ⟨p,hp,mem_sdiff.mpr ⟨hd,?_⟩⟩
      intro hi
      obtain ⟨v,hv,e⟩ := mem_image.mp hi
      exact h v hv e
    · obtain ⟨p,hp⟩ := hne
      have lt := card_lt_card (ssubset_of_subset_of_ne ht eq)
      have hi : ((anchors G O p).image c).card ≤ 1 := card_image_le.trans (cap p (ht hp))
      have h := le_card_sdiff ((anchors G O p).image c) (range 5)
      rw [card_range] at h
      exact (show T.card ≤ (L p).card from by unfold L; omega).trans
        (card_le_card (fun _ hv => mem_biUnion.mpr ⟨p,hp,hv⟩))
  obtain ⟨f,hf,inj⟩ := Hyper.clique_sdr hall
  have safe : ∀ a ∈ P, ∀ b ∈ O, G.Adj a b → f a ≠ c b := by
    intro a h b g e he
    exact (mem_sdiff.mp (hf a h)).2 (mem_image.mpr ⟨b,mem_anchors.mpr ⟨g,e⟩,he.symm⟩)
  refine ⟨fun v => if v ∈ P then f v else c v, ?_, ?_⟩
  · intro a h
    by_cases b : a ∈ P
    · simpa only [b,ite_true] using mem_range.mp (mem_sdiff.mp (hf _ b)).1
    · simpa only [b,ite_false] using hc a ((mem_union.mp h).resolve_left b)
  · intro a h b g e
    by_cases u : a ∈ P <;> by_cases v : b ∈ P <;> simp only [u,v,ite_true,ite_false]
    · exact fun he => e.ne (inj u v he)
    · exact safe _ u _ ((mem_union.mp g).resolve_left v) e
    · exact (safe _ v _ ((mem_union.mp h).resolve_left u) e.symm).symm
    · exact ha _ ((mem_union.mp h).resolve_left u) _ ((mem_union.mp g).resolve_left v) e

/-- Failure forces the same colour at every exterior endpoint. -/
theorem row_failure {c : V → ℕ} (hc : ∀ a ∈ O, c a < 5)
    (ha : ∀ a ∈ O, ∀ b ∈ O, G.Adj a b → c a ≠ c b)
    (size : P.card = 5) (cap : ∀ p ∈ P, degIn G O p ≤ 1)
    (hn : ¬ ColOn G (P ∪ O) 5) :
    ∃ d, ∀ p ∈ P, (anchors G O p).Nonempty ∧ ∀ x ∈ anchors G O p, c x = d := by
  by_contra! no
  apply hn
  apply row_extension hc ha size cap
  intro d _
  obtain ⟨p,hp,h⟩ := no d
  refine ⟨p,hp,fun x hx he => ?_⟩
  have u : ∀ v ∈ anchors G O p, c v = d := by
    intro v hv
    rw [card_le_one.mp (cap p hp) _ hv _ hx,he]
  grind [Finset.Nonempty]

structure UniqueSix (G : SimpleGraph V) [DecidableRel G.Adj] (J Q : Finset V) : Prop where
  sub : Q ⊆ J
  six : G.IsNClique 6 Q
  uniq : ∀ R ⊆ J, G.IsNClique 6 R → R = Q
  delta : ∀ x ∈ J, degIn G J x ≤ 6
  col : ColOn G (J \ Q) 5

namespace UniqueSix

theorem cap (h : UniqueSix G J Q) (hx : x ∈ Q) : degIn G (J \ Q) x ≤ 1 := by
  have h₀ := degIn_union (G := G) (disjoint_sdiff (s := Q) (t := J)) x
  rw [union_sdiff_of_subset h.sub] at h₀
  have := h.delta x (h.sub hx)
  have := clique_deg h.six hx
  omega

theorem fail (h : UniqueSix G J Q) (hr : r ∈ Q) (hn : r ∉ removable G J 5)
    {c : V → ℕ} (hc : ∀ a ∈ J \ Q, c a < 5)
    (ha : ∀ a ∈ J \ Q, ∀ b ∈ J \ Q, G.Adj a b → c a ≠ c b) :
    ∃ d, ∀ p ∈ Q.erase r, (anchors G (J \ Q) p).Nonempty ∧
      ∀ x ∈ anchors G (J \ Q) p, c x = d := by
  have size := card_erase_add_one hr
  have := h.six.card_eq
  apply row_failure hc ha (by omega) (fun p hp => h.cap (mem_erase.mp hp).2)
  intro hcol
  apply hn
  refine mem_removable.mpr ⟨h.sub hr,hcol.mono ?_⟩
  intro v hv
  simp only [mem_erase,mem_union,mem_sdiff] at *
  tauto

theorem other_endpoint (h : UniqueSix G J Q) (hr : r ∈ Q) (hx : x ∈ J \ Q) :
    ∃ b ∈ Q.erase r, ¬ G.Adj b x := by
  by_contra! hn
  have h5 : G.IsNClique 5 (Q.erase r) := by
    refine ⟨fun a ha b hb => h.six.isClique (mem_erase.mp ha).2 (mem_erase.mp hb).2,?_⟩
    have := card_erase_add_one hr
    have := h.six.card_eq
    omega
  have e := h.uniq (insert x (Q.erase r))
    (insert_subset_iff.mpr ⟨(mem_sdiff.mp hx).1,(erase_subset ..).trans h.sub⟩)
    (h5.insert (fun b hb => (hn b hb).symm))
  exact (mem_sdiff.mp hx).2 (e ▸ mem_insert_self ..)

theorem links_retained (h : UniqueSix G J Q) (m : Marks G (J \ Q) X)
    (hr : r ∈ Q) (hn : r ∉ removable G J 5) (hp : y ∈ Q.erase r) :
    ∃ a ∈ keep (J \ Q) X, G.Adj y a := by
  obtain ⟨d,c,a⟩ := h.col
  obtain ⟨_,f⟩ := h.fail hr hn c a
  obtain ⟨u,hu⟩ := (f y hp).1
  obtain ⟨ho,he⟩ := mem_anchors.mp hu
  by_cases hcut : u ∈ cut X
  · obtain ⟨b,hb,hbu⟩ := h.other_endpoint hr ho
    obtain ⟨v,hv⟩ := (f b hb).1
    have ne : u ≠ v := by rintro rfl; exact hbu (mem_anchors.mp hv).2
    obtain ⟨g,g1,g2,ng⟩ := m.inequality (h.col.mono sdiff_subset) hcut (mem_anchors.mp hv).1 ne
    obtain ⟨_,h'⟩ := h.fail hr hn g1 g2
    exact (ng (((h' y hp).2 u hu).trans ((h' b hb).2 v hv).symm)).elim
  · exact ⟨u,mem_sdiff.mpr ⟨ho,hcut⟩,he⟩

theorem five_links (h : UniqueSix G J Q) (m : Marks G (J \ Q) X)
    (hr : r ∈ Q) (hn : r ∉ removable G J 5) : 5 ≤ links G Q (keep (J \ Q) X) := by
  have hc : (Q.erase r).card = 5 := by
    have := card_erase_add_one hr
    have := h.six.card_eq
    omega
  calc
    5 = ∑ _p ∈ Q.erase r, 1 := by simp [hc]
    _ ≤ links G (Q.erase r) (keep (J \ Q) X) :=
      sum_le_sum (fun _ hp => degIn_pos_iff.mpr (h.links_retained m hr hn hp))
    _ ≤ _ := links_mono G (erase_subset ..) Subset.rfl

end UniqueSix
end BK9.Reverse

/-! Removable vertices and tight components of the three-colour side. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J Q : Finset V} {x y z : V} {k : ℕ}

theorem unique_swap {c : V → ℕ} (hc : ∀ a ∈ J.erase y, c a < k)
    (ha : ∀ a ∈ J.erase y, ∀ b ∈ J.erase y, G.Adj a b → c a ≠ c b)
    (hx : x ∈ anchors G J y)
    (hu : ∀ b ∈ anchors G J y, c b = c x → b = x) : x ∈ removable G J k := by
  have he := mem_erase_of_mem_anchors hx
  refine mem_removable.mpr ⟨(mem_erase.mp he).2, ?_⟩
  let f := Function.update c y (c x)
  have eq : ∀ a ∈ J.erase x, G.Adj y a → f y ≠ f a := by
    intro a h e
    simp only [f,Function.update_self,Function.update_of_ne e.ne']
    exact fun hh => (mem_erase.mp h).1 (hu _ (mem_anchors.mpr ⟨(mem_erase.mp h).2,e⟩) hh.symm)
  refine ⟨f,?_,?_⟩
  · intro a h
    by_cases a' : a = y
    · subst a; simpa [f] using hc _ he
    · simpa [f,a'] using hc a (mem_erase.mpr ⟨a',(mem_erase.mp h).2⟩)
  · intro a h b g e
    by_cases a' : a = y
    · subst a; exact eq b g e
    by_cases b' : b = y
    · subst b; exact (eq a h e.symm).symm
    simpa [f,a',b'] using ha a (mem_erase.mpr ⟨a',(mem_erase.mp h).2⟩)
      b (mem_erase.mpr ⟨b',(mem_erase.mp g).2⟩) e

theorem low_propagates (hn : ¬ ColOn G J k) (hy : y ∈ removable G J k)
    (hd : degIn G J y ≤ k) (hx : x ∈ J) (e : G.Adj y x) : x ∈ removable G J k :=
  mem_removable.mpr ⟨hx,colOn_erase_of_adj hn (mem_removable.mp hy).2 hd hx e⟩

/-- An erasure with one extra neighbour leaves at most two neighbours
that cannot be erased. If there are two, they are nonadjacent. -/
theorem missed_pair (hn : ¬ ColOn G J k) (hy : y ∈ removable G J k)
    (hd : degIn G J y ≤ k+1) (hx : x ∈ anchors G J y \ removable G J k)
    (hz : z ∈ anchors G J y \ removable G J k) (hne : x ≠ z) :
    ¬ G.Adj x z ∧ ∀ b ∈ anchors G J y \ removable G J k, b = x ∨ b = z := by
  have eq : degIn G J y = k+1 := by
    by_contra ne
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact b (low_propagates hn hy (by omega) (mem_anchors.mp a).1 (mem_anchors.mp a).2)
  obtain ⟨c,hc,ha⟩ := (mem_removable.mp hy).2
  have dup : ∀ b ∈ anchors G J y \ removable G J k,
      ∃ w ∈ anchors G J y, w ≠ b ∧ c w = c b := by
    intro b hb
    obtain ⟨a,g⟩ := mem_sdiff.mp hb
    by_contra! h
    exact g (unique_swap hc ha a fun w hw e => Classical.byContradiction fun ne => h _ hw ne e)
  have a := (mem_sdiff.mp hx).1
  have b := (mem_sdiff.mp hz).1
  obtain ⟨e,h⟩ := repeat_unique eq (image_anchors_eq_range hn hc ha) a b hne (dup x hx) (dup z hz)
  exact ⟨fun ad => ha _ (mem_erase_of_mem_anchors a) _ (mem_erase_of_mem_anchors b) ad e,
    fun w h' => h w (mem_sdiff.mp h').1 (dup w h')⟩

theorem rem_neighbors (hn : ¬ ColOn G J k) (hy : y ∈ removable G J k)
    (hd : degIn G J y = k+1) : k-1 ≤ degIn G (removable G J k) y := by
  let B := anchors G J y \ removable G J k
  have bound : B.card ≤ 2 := by
    by_contra! hlt
    obtain ⟨a,ha,b,hb,d,hd',_,h1,h2⟩ := two_lt_card.mp hlt
    exact ((missed_pair hn hy hd.le ha hb (by grind)).2 d hd').elim h1.symm h2.symm
  have e : anchors G J y ∩ removable G J k = anchors G (removable G J k) y := by
    ext; simp only [mem_inter,mem_anchors,mem_removable]; tauto
  have h := card_sdiff_add_card_inter (anchors G J y) (removable G J k)
  rw [e] at h
  unfold B at bound
  unfold degIn at *
  omega

theorem six_removable (hn : ¬ ColOn G J 5) (hy : y ∈ removable G J 5)
    (hd : degIn G J y ≤ 6) (hs : Q ⊆ J) (hq : G.IsNClique 6 Q) :
    (Q \ removable G J 5).card ≤ 1 := by
  have hyq : y ∈ Q := by
    by_contra h
    have hm : Q ⊆ J.erase y := by
      intro z hz; exact mem_erase.mpr ⟨by grind,hs hz⟩
    obtain ⟨c,hc,ha⟩ := (mem_removable.mp hy).2
    have a : Set.MapsTo c Q (range 5) := fun v hv => mem_range.mpr (hc v (hm hv))
    have b : Set.InjOn c Q := by
      intro v hv w hw eq
      by_contra ne
      exact ha v (hm hv) w (hm hw) (hq.isClique hv hw ne) eq
    have hc' := card_le_card_of_injOn c a b
    rw [hq.card_eq,card_range] at hc'
    omega
  have a : Q \ removable G J 5 ⊆ anchors G J y \ removable G J 5 := by
    intro w hw
    obtain ⟨b,c⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨mem_anchors.mpr ⟨hs b,hq.isClique hyq b (by grind)⟩,c⟩
  apply card_le_one.mpr
  intro v hv w hw
  by_contra ne
  exact (missed_pair hn hy hd (a hv) (a hw) ne).1
    (hq.isClique (mem_sdiff.mp hv).1 (mem_sdiff.mp hw).1 ne)

theorem UniqueSix.nonremovable_bounds {r : V} {X : Finset (Finset V)} (h : UniqueSix G J Q) (m : Marks G (J \ Q) X)
    (hn : ¬ ColOn G J 5) (hy : y ∈ removable G J 5)
    (hs : r ∈ Q) (hr : r ∉ removable G J 5) :
    5 ≤ links G Q (keep (J \ Q) X) ∧ 5 ≤ (Q ∩ removable G J 5).card := by
  have a := six_removable hn hy (h.delta _ (mem_removable.mp hy).1) h.sub h.six
  have b := card_sdiff_add_card_inter Q (removable G J 5)
  have := h.six.card_eq
  exact ⟨h.five_links m hs hr,by omega⟩
end BK9.Reverse

/-! Local comparison of the two choices at the unique six-clique.
Instead of a second optimisation kernel, use the score on J including
the six-clique. This counts the five extra clique edges twice. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q P L J : Finset V} {X Y Z : Finset (Finset V)} {r x : V}

def Hit (Q P : Finset V) : Prop := ¬ Disjoint Q P

/-- Only the intersection consequence needed for comparing scores. -/
def Parts (G : SimpleGraph V) : Prop :=
  ∀ A B C, G.IsNClique 6 A → G.IsNClique 6 B → G.IsNClique 6 C →
    Hit A B → Hit B C → Hit A C

theorem even_edges (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) :
    e2 G Q % 2 = 0 := by
  induction Q using Finset.induction_on with
  | empty => simp [e2]
  | @insert v T hn ih => rw [e2_insert hn]; omega

theorem even_score (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (X : Finset (Finset V)) :
    score G Q X % 2 = 0 := by
  unfold score
  have := even_edges G (keep Q X)
  omega

omit [DecidableRel G.Adj] in
theorem unique_minus (a : G.IsNClique 6 Q) (hr : r ∈ Q) : G.IsNClique 5 (Q.erase r) := by
  refine ⟨fun _ h _ g => a.isClique (mem_erase.mp h).2 (mem_erase.mp g).2,?_⟩
  have := card_erase_add_one hr
  have := a.card_eq
  omega

structure Whole (G : SimpleGraph V) [DecidableRel G.Adj] (J Q : Finset V) : Prop
    extends UniqueSix G J Q where
  parts : Parts G
  trace : ∀ K, G.IsNClique 6 K → Hit K Q → K ∩ J ⊆ Q

namespace Whole

theorem own (a : Whole G J Q) (hr : r ∈ Q) : Node G (J.erase r) (Q.erase r) := by
  refine ⟨erase_subset_erase _ a.sub,unique_minus a.six hr,Q,a.six,erase_subset ..,?_⟩
  intro L hL h v hv
  obtain ⟨hl,he⟩ := mem_inter.mp hv
  exact mem_erase.mpr ⟨(mem_erase.mp he).1,a.trace _ hL h
    (mem_inter.mpr ⟨hl,(mem_erase.mp he).2⟩)⟩

theorem lift (a : Whole G J Q) (s : J \ Q ⊆ L) (t : L ⊆ J)
    (n : Node G (J \ Q) P) : Node G L P := by
  obtain ⟨p,h5,K,k,i,u⟩ := n
  refine ⟨p.trans s,h5,K,k,i,fun R c d v hv => ?_⟩
  obtain ⟨b,hb⟩ := mem_inter.mp hv
  apply u _ c d
  refine mem_inter.mpr ⟨b,mem_sdiff.mpr ⟨t hb,?_⟩⟩
  intro vq
  have j : Hit K Q := a.parts K R Q k c a.six
    (fun he => d he.symm) (fun he => disjoint_left.mp he b vq)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < P.card from by rw [h5.card_eq]; decide)
  exact (mem_sdiff.mp (p hw)).2
    (a.trace _ k j (mem_inter.mpr ⟨i hw,(mem_sdiff.mp (p hw)).1⟩))

theorem off (a : Whole G J Q) (s : J \ Q ⊆ L) (t : L ⊆ J)
    (n : Node G L P) (ne : L ∩ Q ≠ P) : Node G (J \ Q) P := by
  obtain ⟨p,h5,K,k,i,u⟩ := n
  have hd : Disjoint K Q := by
    by_contra hh
    apply ne
    apply Subset.antisymm
    · rw [inter_comm]; exact u Q a.six (fun h => hh h.symm)
    · exact subset_inter p ((subset_inter i (p.trans t)).trans (a.trace K k hh))
  refine ⟨fun v hv => mem_sdiff.mpr ⟨t (p hv),disjoint_left.mp hd (i hv)⟩,
    h5,K,k,i,fun R c d => ?_⟩
  exact (inter_subset_inter Subset.rfl s).trans (u R c d)

theorem at_full (a : Whole G J Q) : Nodes G J X ↔ Nodes G (J \ Q) X := by
  constructor
  · intro n P hp
    apply a.off sdiff_subset Subset.rfl (n P hp)
    rw [inter_eq_right.mpr a.sub]
    intro eq
    have h := (n P hp).2.1.card_eq
    rw [← eq,a.six.card_eq] at h
    contradiction
  · exact fun n P hp => a.lift sdiff_subset Subset.rfl (n P hp)

theorem subErase (hr : r ∈ Q) : J \ Q ⊆ J.erase r := by
  intro v hv
  exact mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp hv).2 hr,(mem_sdiff.mp hv).1⟩

theorem at_erase (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J.erase r) X)
    (hne : Q.erase r ∉ X) : Nodes G (J \ Q) X := by
  intro P hp
  apply a.off (subErase hr) (erase_subset ..) (n _ hp)
  have eq : J.erase r ∩ Q = Q.erase r := by ext; simp; have := a.sub; grind
  rw [eq]
  rintro rfl
  exact hne hp

theorem extend (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J \ Q) X) :
    Nodes G (J.erase r) X :=
  fun P h => a.lift (subErase hr) (erase_subset ..) (n P h)

theorem fresh (hr : r ∈ Q) (n : Nodes G (J \ Q) X) (a : Whole G J Q) :
    Q.erase r ∉ X := by
  intro hm
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (Q.erase r).card by
    rw [(unique_minus a.six hr).card_eq]; decide)
  exact (mem_sdiff.mp ((n _ hm).1 hv)).2 (mem_erase.mp hv).2

theorem add (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J \ Q) X) :
    Nodes G (J.erase r) (insert (Q.erase r) X) := by
  intro P h
  rcases mem_insert.mp h with rfl | hp
  · exact a.own hr
  exact a.extend hr n P hp

theorem deleted (J Q : Finset V) (r : V) (X : Finset (Finset V)) (hr : r ∈ Q) :
    keep (J.erase r) (insert (Q.erase r) X) = keep (J \ Q) X := by
  ext v
  simp only [keep,cut,biUnion_insert,id,mem_sdiff,mem_erase,mem_union]
  grind

theorem deleteScore (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J \ Q) X) :
    score G (J.erase r) (insert (Q.erase r) X) = score G (J \ Q) X + 24 := by
  unfold score
  rw [deleted _ _ _ _ hr,card_insert_of_notMem (a.fresh hr n)]
  omega

theorem kept (a : Whole G J Q) (n : Nodes G (J \ Q) X) :
    keep J X = Q ∪ keep (J \ Q) X := by
  ext v
  have := a.sub
  have := n.sub
  simp only [keep,mem_union,mem_sdiff]
  grind

theorem fullScore (a : Whole G J Q) (n : Nodes G (J \ Q) X) :
    score G J X = score G (J \ Q) X + 30 + 2 * links G Q (keep (J \ Q) X) := by
  have e : e2 G Q = 30 := by
    calc
      _ = ∑ _v ∈ Q, 5 := sum_congr rfl fun v h => by have := clique_deg a.six h; omega
      _ = _ := by simp [a.six.card_eq]
  have dj : Disjoint Q (keep (J \ Q) X) :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp (mem_sdiff.mp g).1).2 h
  unfold score
  rw [a.kept n,edges_join G dj,e]
  omega

theorem retainScore (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J \ Q) X) :
    score G (J.erase r) X + 10 + 2 * degIn G (keep (J \ Q) X) r = score G J X := by
  have dj : Disjoint Q (keep (J \ Q) X) :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp (mem_sdiff.mp g).1).2 h
  have h : r ∈ keep J X := by rw [a.kept n]; exact mem_union_left _ hr
  have e := e2_erase (G := G) h
  have eq : (keep J X).erase r = keep (J.erase r) X := by ext; simp [keep,and_assoc]
  rw [eq,show degIn G (keep J X) r = 5 + degIn G (keep (J \ Q) X) r by
    rw [a.kept n,degIn_union dj]; have := clique_deg a.six hr; omega] at e
  unfold score
  omega

end Whole
end BK9.Reverse

/-! Essential omissions and both extremal retained sets. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q P J D : Finset V} {X Y Z W : Finset (Finset V)} {r y : V}

structure Inner (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) : Prop extends Peak G D X where
  most : ∀ Y, Peak G D Y → Y.card ≤ X.card

theorem Inner.ge (h : Inner G D X) (g : Peak G D Y) : Y ⊆ X :=
  (subset_union_right (s₁ := X)).trans
    (eq_of_subset_of_card_le subset_union_left (h.most _ (h.toPeak.lattice g).2)).symm.subset

theorem inner_exists [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    ∃ X, Inner G D X := by
  classical
  obtain ⟨Y,m⟩ := marks_exists G D
  obtain ⟨X,hx,hm⟩ := exists_max_image (univ.filter (Peak G D)) card
    ⟨Y,mem_filter.mpr ⟨mem_univ _,m.toPeak⟩⟩
  exact ⟨X,(mem_filter.mp hx).2,fun T ht => hm _ (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

theorem Peak.eq (h : Peak G D X) (j : Peak G D Y) : score G D X = score G D Y :=
  (j.best _ h.nodes).antisymm (h.best _ j.nodes)

theorem keep_anti (J : Finset V) (s : X ⊆ Y) : keep J Y ⊆ keep J X := by
  intro z hz
  obtain ⟨a,b⟩ := mem_sdiff.mp hz
  exact mem_sdiff.mpr ⟨a,fun h => b (mem_cut.mpr (by
    obtain ⟨P,hp,hz⟩ := mem_cut.mp h
    exact ⟨P,s hp,hz⟩))⟩

def essential (G : SimpleGraph V) [DecidableRel G.Adj] (J Q : Finset V)
    (X : Finset (Finset V)) := Q.filter (fun r => 0 < degIn G (keep (J \ Q) X) r)

@[simp] theorem mem_essential :
    r ∈ essential G J Q X ↔ r ∈ Q ∧ 0 < degIn G (keep (J \ Q) X) r := mem_filter

namespace Whole

theorem essential_link (a : Whole G J Q) (hr : r ∈ essential G J Q X) :
    degIn G (keep (J \ Q) X) r = 1 := by
  obtain ⟨h,t⟩ := mem_essential.mp hr
  exact Nat.le_antisymm ((degIn_mono sdiff_subset r).trans (a.cap h)) t

theorem essential_count (a : Whole G J Q) (o : Peak G (J \ Q) Z) (n : Nodes G (J \ Q) X) :
    score G J X ≤ score G (J \ Q) Z + 30 + 2 * (essential G J Q X).card := by
  rw [a.fullScore n]
  have eq : links G Q (keep (J \ Q) X) = (essential G J Q X).card := by
    unfold links essential
    rw [card_filter]
    refine sum_congr rfl fun u hu => ?_
    have h := (degIn_mono (G := G) (show keep (J \ Q) X ⊆ J \ Q from sdiff_subset) u).trans (a.cap hu)
    split <;> omega
  rw [eq]
  have := o.best _ n
  omega

/-- In the non-removable case all five other members have exterior
links to the largest A-optimum. Thus B ≥ A+3 in undoubled units. -/
theorem heavy (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Peak G J X)
    (hr : r ∈ Q) (hn : r ∉ removable G J 5) : score G (J \ Q) Z + 40 ≤ score G J X := by
  have h := b.best _ (a.at_full.mpr o.nodes)
  rw [a.fullScore o.nodes] at h
  have := a.toUniqueSix.five_links o hr hn
  omega

theorem all_omit (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Peak G J X)
    (lt : score G J X < score G (J \ Q) Z + 40) : Q ⊆ removable G J 5 :=
  fun _ hr => Classical.byContradiction fun hn => lt.not_ge (a.heavy o b hr hn)

theorem many (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Peak G J X)
    (hn : ¬ ColOn G J 5) (hy : y ∈ removable G J 5)
    (gt : score G (J \ Q) Z + 34 < score G J X) :
    3 ≤ (essential G J Q X ∩ removable G J 5).card := by
  have p := a.essential_count o.toPeak (a.at_full.mp b.nodes)
  by_cases lt : score G J X < score G (J \ Q) Z + 40
  · have s : essential G J Q X ⊆ removable G J 5 :=
      (filter_subset ..).trans (a.all_omit o b lt)
    rw [inter_eq_left.mpr s]; omega
  · have e := six_removable hn hy (a.delta _ (mem_removable.mp hy).1) a.sub a.six
    have := (card_le_card (sdiff_subset_sdiff (show essential G J Q X ⊆ Q from
      filter_subset ..) (Subset.rfl (s := removable G J 5)))).trans e
    have := card_sdiff_add_card_inter (essential G J Q X) (removable G J 5)
    omega

theorem essential_on_peak (a : Whole G J Q) (b : Inner G J X) (hr : r ∈ essential G J Q X)
    (p : Peak G J Y) :
    score G (J.erase r) Y + 12 = score G J X := by
  obtain ⟨h,t⟩ := mem_essential.mp hr
  have hy : r ∈ essential G J Q Y :=
    mem_essential.mpr ⟨h,t.trans_le (degIn_mono (keep_anti _ (b.ge p)) _)⟩
  have e := a.retainScore h (a.at_full.mp p.nodes)
  rw [a.essential_link hy,p.eq b.toPeak] at e
  omega

theorem essential_upper (a : Whole G J Q) (b : Inner G J X) (hr : r ∈ essential G J Q X)
    (n : Nodes G (J \ Q) Y) :
    score G (J.erase r) Y + 12 ≤ score G J X := by
  by_cases eq : score G J X = score G J Y
  · exact (a.essential_on_peak b hr (show Peak G J Y from
      ⟨a.at_full.mpr n,fun T h => (b.best _ h).trans eq.le⟩)).le
  have := b.best _ (a.at_full.mpr n)
  have := a.retainScore (mem_essential.mp hr).1 n
  have := even_score G J X
  have := even_score G J Y
  omega

theorem cases_nodes (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J.erase r) W) :
    Nodes G (J \ Q) W ∨ ∃ T, Nodes G (J \ Q) T ∧ W = insert (Q.erase r) T := by
  by_cases h : Q.erase r ∈ W
  · exact Or.inr ⟨W.erase (Q.erase r),a.at_erase hr (n.mono (erase_subset ..))
      (notMem_erase _ _), (insert_erase h).symm⟩
  exact Or.inl (a.at_erase hr n h)

/-- When B>A an essential omission retains the five-clique,
with exactly the markings of the largest B-optimum. -/
theorem retain (a : Whole G J Q) (o : Marks G (J \ Q) Z)
    (b : Inner G J X) (p : Marks G J Y)
    (gt : score G (J \ Q) Z + 34 < score G J X) (hr : r ∈ essential G J Q X) :
    Marks G (J.erase r) Y := by
  have h := (mem_essential.mp hr).1
  have cap : ∀ W, Nodes G (J.erase r) W → score G (J.erase r) W + 12 ≤ score G J X := by
    intro W n
    rcases a.cases_nodes h n with nw|⟨T,nt,rfl⟩
    · exact a.essential_upper b hr nw
    rw [a.deleteScore h nt]
    have := o.best _ nt
    have := even_score G J X
    have := even_score G (J \ Q) Z
    omega
  have e := a.essential_on_peak b hr p.toPeak
  have peak : Peak G (J.erase r) Y :=
    ⟨a.extend h (a.at_full.mp p.nodes),fun W n => by have := cap W n; omega⟩
  refine ⟨peak,fun W pw => ?_⟩
  have sub := p.le b.toPeak
  have g : r ∈ essential G J Q Y := mem_essential.mpr
    ⟨h,(mem_essential.mp hr).2.trans_le (degIn_mono (keep_anti _ sub) _)⟩
  let T := Y ∩ W
  have tp : Peak G (J.erase r) T := (peak.lattice pw).1
  have j : T ⊆ Y := inter_subset_left
  have hT := (a.at_full.mp p.nodes).mono j
  have htr := a.essential_link (X := T) (r := r) (mem_essential.mpr
    ⟨h,(mem_essential.mp g).2.trans_le (degIn_mono (keep_anti _ j) _)⟩)
  have te := a.retainScore h hT
  have := tp.eq peak
  have pp : Peak G J T :=
    ⟨a.at_full.mpr hT,fun A n => by have := b.best _ n; omega⟩
  exact (p.few T pp).trans (card_le_card inter_subset_right)

end Whole
end BK9.Reverse

/-! The three cases B<A, B=A, B>A for the unique six-clique. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q P J D : Finset V} {X Y Z W : Finset (Finset V)} {r y : V}

theorem Marks.eq (m : Marks G J X) (n : Marks G J Y) : X = Y :=
  Subset.antisymm (m.le n.toPeak) (n.le m.toPeak)

namespace Whole

theorem drop (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Inner G J X)
    (hr : r ∈ Q) (le : score G J X ≤ score G (J \ Q) Z + 34)
    (ok : score G J X < score G (J \ Q) Z + 34 ∨ r ∈ essential G J Q X) :
    Marks G (J.erase r) (insert (Q.erase r) Z) := by
  have low : ∀ W, Nodes G (J \ Q) W →
      score G (J.erase r) W < score G (J \ Q) Z + 24 := by
    intro T h
    rcases ok with lt|e
    · have := b.best _ (a.at_full.mpr h)
      have := a.retainScore hr h
      omega
    · have := a.essential_upper b e h
      omega
  have eq := a.deleteScore hr o.nodes
  have p : Peak G (J.erase r) (insert (Q.erase r) Z) := by
    refine ⟨a.add hr o.nodes,fun W n => ?_⟩
    rcases a.cases_nodes hr n with w|⟨T,t,rfl⟩
    · have := low _ w; omega
    rw [a.deleteScore hr t,eq]
    exact Nat.add_le_add_right (o.best _ t) _
  refine ⟨p,fun W w => ?_⟩
  have := w.eq p
  rcases a.cases_nodes hr w.nodes with h|⟨T,t,rfl⟩
  · have := low _ h; omega
  have et := a.deleteScore hr t
  have tp : Peak G (J \ Q) T := ⟨t,fun R n => by have := o.best R n; omega⟩
  rw [card_insert_of_notMem (a.fresh hr o.nodes),card_insert_of_notMem (a.fresh hr t)]
  exact Nat.succ_le_succ (o.few T tp)

/-- At the equal scores, a nonessential omission admits a retained
maximiser. Hence its largest optimum cannot delete the five-clique. -/
theorem retain_tie (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Inner G J X)
    (hr : r ∈ Q) (eq : score G J X = score G (J \ Q) Z + 34)
    (hn : r ∉ essential G J Q X) :
    Peak G (J.erase r) X ∧ Peak G (J.erase r) (insert (Q.erase r) Z) := by
  have nx := a.at_full.mp b.nodes
  have h : degIn G (keep (J \ Q) X) r = 0 := by
    by_contra! ne
    exact hn (mem_essential.mpr ⟨hr, Nat.pos_of_ne_zero ne⟩)
  have e := a.retainScore hr nx
  rw [h] at e
  have k := a.deleteScore hr o.nodes
  have p : Peak G (J.erase r) X := by
    refine ⟨a.extend hr nx,fun W w => ?_⟩
    rcases a.cases_nodes hr w with n|⟨T,t,rfl⟩
    · have := b.best _ (a.at_full.mpr n)
      have := a.retainScore hr n
      omega
    rw [a.deleteScore hr t]
    have := o.best _ t
    omega
  exact ⟨p,a.add hr o.nodes,fun T t => by have := p.best _ t; omega⟩

theorem keep_lt (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Inner G J X)
    (hr : r ∈ Q) (eq : score G J X = score G (J \ Q) Z + 34)
    (hn : r ∉ essential G J Q X) (m : Marks G (J.erase r) Y) :
    (keep (J \ Q) Z).card < (keep (J.erase r) Y).card ∧
    score G (J.erase r) Y = score G (J \ Q) Z + 24 := by
  obtain ⟨p,q⟩ := a.retain_tie o b hr eq hn
  refine ⟨?_,(m.toPeak.eq q).trans (a.deleteScore hr o.nodes)⟩
  have lt := card_lt_card (ssubset_of_subset_of_ne (m.le q) (by
    intro e
    have hm : Q.erase r ∈ Y := by rw [e]; exact mem_insert_self ..
    exact a.fresh hr (a.at_full.mp b.nodes) (m.le p hm)))
  rw [← deleted J Q r Z hr]
  have := q.nodes.size
  have := m.nodes.size
  omega

variable [Fintype V]

/-- The omitted member must be essential at a tie. -/
theorem force_tie (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Inner G J X)
    (hy : y ∈ Q) (eq : score G J X = score G (J \ Q) Z + 34)
    (m : Best G (J.erase y) Y) (swap : ∀ r ∈ removable G J 5, MaxSplit G (J.erase r)) :
    y ∈ essential G J Q X := by
  by_contra h
  obtain ⟨lt,e⟩ := a.keep_lt o b hy eq h m.marks
  have c := a.essential_count o.toPeak (a.at_full.mp b.nodes)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (essential G J Q X).card by omega)
  have rq := (mem_essential.mp hr).1
  have sp := swap r (a.all_omit o b.toPeak (by omega) rq)
  have cnt := m.minKeep _ _ sp (a.drop o b rq eq.le (.inr hr))
    ((a.deleteScore rq o.nodes).trans e.symm)
  rw [deleted _ _ _ _ rq] at cnt
  exact lt.not_ge cnt

/-- When B>A, a nonessential omission would lose a unit in the first priority. -/
theorem force_heavy (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Inner G J X)
    (p : Marks G J W) (gt : score G (J \ Q) Z + 34 < score G J X)
    (hy : y ∈ Q) (hn : ¬ ColOn G J 5) (hrem : y ∈ removable G J 5)
    (m : Best G (J.erase y) Y) (swap : ∀ r ∈ removable G J 5, MaxSplit G (J.erase r)) :
    y ∈ essential G J Q X := by
  by_contra h
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (essential G J Q X ∩ removable G J 5).card by
    have := a.many o b.toPeak hn hrem gt; omega)
  obtain ⟨re,rr⟩ := mem_inter.mp hr
  have e := a.essential_on_peak b re p.toPeak
  have := m.minScore _ _ (swap _ rr) (a.retain o b p gt re)
  have nx := a.at_full.mp b.nodes
  have := m.marks.best _ (a.extend hy nx)
  have t := a.retainScore hy nx
  have u : degIn G (keep (J \ Q) X) y = 0 := by
    by_contra! ne
    exact h (mem_essential.mpr ⟨hy,Nat.pos_of_ne_zero ne⟩)
  omega
end Whole

theorem Best.change [Fintype V] (m : Best G D X) (sp : MaxSplit G J) (n : Marks G J Y)
    (eq : score G J Y = score G D X) (sz : (keep J Y).card = (keep D X).card) :
    Best G J Y := by
  refine ⟨sp,n,fun F Z a b => eq.le.trans (m.minScore F Z a b),fun F Z a b e => ?_⟩
  exact sz.le.trans (m.minKeep F Z a b (e.trans eq))

end BK9.Reverse

/-! The exchange theorem for one six-clique. A marked clique has all moves
or at least two essential moves. An unmarked clique has at least three
essential removable members, including the present omission. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J Q : Finset V} {X Y Z : Finset (Finset V)} {y r : V}

omit [DecidableRel G.Adj] in
theorem full_swap (s : MaxSplit G (J.erase y)) (hy : y ∈ J)
    (hy' : y ∈ removable G (J.erase y)ᶜ 3) :
    ∀ r ∈ removable G J 5, MaxSplit G (J.erase r) := by
  intro z hz
  have t := s.exchange hy' (z := z) (by rwa [insert_erase hy])
  rwa [insert_erase hy] at t

theorem Best.charge (g : Minimum G) (m : Best G (J.erase y) X)
    (h : y ∈ removable G (J.erase y)ᶜ 3)
    (d : degIn G J y = 6) : degIn G (J.erase y)ᶜ y = 3 := by
  have := (m.split.1.feasible h).degIn_add_le.trans (g.degree_le y)
  rw [degIn_erase_self,degIn_erase_self] at this
  have := m.split.1.degree g h
  omega

namespace Whole

omit [Fintype V] in
theorem missing_marks (a : Whole G J Q) (b : Inner G J X) (p : Marks G J Y)
    (hr : r ∈ essential G J Q X) :
    degIn G J r = 6 ∧ degIn G (cut Y) r = 0 := by
  obtain ⟨rq,t⟩ := mem_essential.mp hr
  have he := degIn_mono (G := G) (keep_anti (J \ Q) (p.le b.toPeak)) r
  have cap := a.cap rq
  have hsub := (a.at_full.mp p.nodes).sub
  have e := degIn_union (G := G) (disjoint_sdiff (s := cut Y) (t := J \ Q)) r
  rw [union_sdiff_of_subset hsub] at e
  have f := degIn_union (G := G) (disjoint_sdiff (s := Q) (t := J)) r
  rw [union_sdiff_of_subset a.sub] at f
  have := clique_deg a.six rq
  unfold keep at *
  omega

/-- Specialise the exchange argument to a unique six-clique. The two alternatives
distinguish a changing mark from a family of ordinary moves. -/
theorem moves (a : Whole G J Q) (m : Best G (J.erase y) Y) (g : Minimum G)
    (hy : y ∈ Q) (h : y ∈ removable G (J.erase y)ᶜ 3) :
    (∃ Z, Nodes G (J \ Q) Z ∧ Y = insert (Q.erase y) Z ∧
      ∃ E ⊆ Q, y ∈ E ∧ 2 ≤ E.card ∧ (E = Q ∨ ∀ v ∈ E, degIn G J v = 6) ∧
      ∀ v ∈ E, Best G (J.erase v) (insert (Q.erase v) Z)) ∨
    (Q.erase y ∉ Y ∧ ∃ E ⊆ Q, y ∈ E ∧ 3 ≤ E.card ∧
      ∀ v ∈ E, Best G (J.erase v) Y ∧ degIn G J v = 6 ∧ degIn G (cut Y) v = 0) := by
  obtain ⟨Z,o⟩ := marks_exists G (J \ Q)
  obtain ⟨X,b⟩ := inner_exists G J
  obtain ⟨W,p⟩ := marks_exists G J
  have swap := full_swap m.split (a.sub hy) h
  have hn := m.split.1.not_five g h
  rw [insert_erase (a.sub hy)] at hn
  have hrem := mem_removable.mpr ⟨a.sub hy,m.split.1.1⟩
  by_cases le : score G J X ≤ score G (J \ Q) Z + 34
  · left
    have hall := a.all_omit o b.toPeak (by omega)
    have alt : score G J X < score G (J \ Q) Z + 34 ∨ y ∈ essential G J Q X :=
      le.lt_or_eq.imp_right fun eq => a.force_tie o b hy eq m swap
    have he := m.marks.eq (a.drop o b hy le alt)
    have change : ∀ v ∈ Q, (score G J X < score G (J \ Q) Z + 34 ∨
        v ∈ essential G J Q X) → Best G (J.erase v) (insert (Q.erase v) Z) := by
      intro v hv hv'
      refine m.change (swap _ (hall hv)) (a.drop o b hv le hv') ?_ ?_
      · rw [he,a.deleteScore hv o.nodes,a.deleteScore hy o.nodes]
      · rw [he,deleted _ _ _ _ hv,deleted _ _ _ _ hy]
    refine ⟨Z,o.nodes,he,?_⟩
    rcases le.lt_or_eq with lt|eq
    · exact ⟨Q,Subset.rfl,hy,by rw [a.six.card_eq]; decide,Or.inl rfl,
        fun v hv => change v hv (.inl lt)⟩
    have := a.essential_count o.toPeak (a.at_full.mp b.nodes)
    exact ⟨essential G J Q X,filter_subset ..,alt.resolve_left (by omega),by omega,
      Or.inr (fun _ hv => (a.missing_marks b p hv).1),
      fun _ hv => change _ (mem_essential.mp hv).1 (.inr hv)⟩
  · right
    have gt := not_le.mp le
    have ey := a.force_heavy o b p gt hy hn hrem m swap
    have he := m.marks.eq (a.retain o b p gt ey)
    subst Y
    refine ⟨a.fresh hy (a.at_full.mp p.nodes),essential G J Q X ∩ removable G J 5,
      inter_subset_left.trans (filter_subset ..),mem_inter.mpr ⟨ey,hrem⟩,
      a.many o b.toPeak hn hrem gt,?_⟩
    intro v hv
    obtain ⟨ess,rem⟩ := mem_inter.mp hv
    have vq := (mem_essential.mp ess).1
    have n := a.retain o b p gt ess
    refine ⟨m.change (swap _ rem) n ?_ ?_,a.missing_marks b p ess⟩
    · have := a.essential_on_peak b ess p.toPeak
      have := a.essential_on_peak b ey p.toPeak
      omega
    · have e := n.nodes.size
      have f := m.marks.nodes.size
      rw [card_erase_of_mem (a.sub vq)] at e
      rw [card_erase_of_mem (a.sub hy)] at f
      omega

end Whole
end BK9.Reverse

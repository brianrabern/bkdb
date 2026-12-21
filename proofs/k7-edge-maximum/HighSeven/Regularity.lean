import HighSeven.Hall
import HighSeven.Foundations

/-! ## RegularCut -/

section
open Finset
namespace BK9.F.Quota
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Finset (Finset V)} {Q A T : Finset V} {n : ℕ} {a i j k : V}
  {b : V → Finset ℕ}

structure Regular (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Finset ℕ)
    (n : ℕ) (X : Finset (Finset V)) : Prop extends Game G b n X where
  localEq : ∀ Q ∈ X, incident G b X Q = 2*(n-1)
  off : ∀ i ∈ cut X, b i = ∅

theorem Regular.boundary (g : Regular G b n X) (m : Q ∈ X)
    (s : Y ⊆ X.erase Q) :
    load G b (cut Y) + links G Q (cut Y) ≤ rate n * Y.card := by
  have yx := s.trans (erase_subset ..)
  have all (P) (p : P ∈ Y) : links G P (cut X) = rate n := by
    have pm := yx p
    have e := links_union G P (g.drop pm)
    rw [← cut_drop pm] at e
    have d : links G P P = n * (n-1) := by
      have k : links G P P = ∑ _i ∈ P, (n-1) := sum_congr rfl
        fun i h => by have := clique_deg (g.cl _ pm) h; omega
      rw [k,sum_const,smul_eq_mul,(g.cl _ pm).card_eq]
    have eq := g.localEq _ pm
    have empty : (∑ i ∈ P, (b i).card) = 0 :=
      sum_eq_zero fun i h => by rw [g.off i (cut_mem pm h),card_empty]
    rw [inc,empty,zero_add] at eq
    rwa [d,eq] at e
  have total : links G (cut Y) (cut X) = ∑ Q ∈ Y, links G Q (cut X) :=
    sum_biUnion (g.toGroups.mono yx).dis
  rw [sum_congr rfl all,sum_const,smul_eq_mul,Nat.mul_comm] at total
  have le := links_mono (G := G) (Subset.refl (cut Y)) (union_subset (cut_sub yx) (cut_mem m))
  have dis := g.apart m yx (fun h => (mem_erase.mp (s h)).1 rfl)
  rw [links_union G _ dis.symm,total,links_symm G (cut Y) Q] at le
  have empty : (∑ i ∈ cut Y, (b i).card) = 0 :=
    sum_eq_zero fun i h => by rw [g.off i (cut_sub yx h),card_empty]
  rwa [load,empty,mul_zero,add_zero]

theorem Regular.one (g : Regular G b n X) (m : Q ∈ X) (im : i ∈ Q)
    (r : extra G b X Q i = 1) : ∃ a, Sole G b X Q i a := by
  have d := r
  rw [extra,g.off i (cut_mem m im),card_empty,zero_add,degIn] at d
  obtain ⟨a,h⟩ := card_pos.mp (show 0 < (anchors G (cut (X.erase Q)) i).card by omega)
  exact ⟨a,r,mem_anchors.mp h⟩

theorem Regular.pair (g : Regular G b n X) (m : Q ∈ X) (im : i ∈ Q) (jm : j ∈ Q)
    (ij : i ≠ j) (u : Sole G b X Q i a) (v : Sole G b X Q j a) :
    anchors G Q a = {i,j} :=
  (eq_of_subset_of_card_le (Hyper.pair_subset_of_mem (mem_anchors.mpr ⟨im,u.2.2.symm⟩)
    (mem_anchors.mpr ⟨jm,v.2.2.symm⟩)) (by rw [card_pair ij]; exact g.used m u.2.1)).symm

theorem Regular.pay (g : Regular G b n X) (t : Tight G b n X) (m : Q ∈ X)
    (km : k ∈ Q) (pair : (anchors G Q a).card = 2) (ao : a ∉ T)
    (ts : T ⊆ anchors G (cut (X.erase Q)) k) (sz : T.card = 2)
    (Y) (s : Y ⊆ X.erase Q) : load G b (cut Y) +
      2 * (if a ∈ cut Y then (cut Y ∩ T).card else 0) ≤ rate n * Y.card := by
  split
  · rename_i ay
    obtain ⟨R,r,_⟩ := mem_cut.mp ay
    have debt := t.rest g.toGame m s ⟨R,r⟩
    by_cases few : (cut Y ∩ T).card ≤ 1
    · omega
    have ts' : T ⊆ cut Y :=
      (eq_of_subset_of_card_le (show cut Y ∩ T ⊆ T from inter_subset_right) (by omega)) ▸
        (show cut Y ∩ T ⊆ cut Y from inter_subset_left)
    have bd := g.boundary m s
    rw [links_symm] at bd
    have le : (∑ z ∈ insert a T, degIn G Q z) ≤ links G (cut Y) Q :=
      sum_le_sum_of_subset (insert_subset ay ts')
    have h := sum_le_sum (s := T) (f := fun _ => 1) (g := degIn G Q) (by
      intro z zm
      exact card_pos.mpr ⟨k,mem_anchors.mpr ⟨km,(mem_anchors.mp (ts zm)).2.symm⟩⟩)
    rw [sum_const,smul_eq_mul,mul_one] at h
    rw [sum_insert ao,show degIn G Q a = 2 from pair] at le
    have := card_le_card (show cut Y ∩ T ⊆ T from inter_subset_right)
    omega
  simp only [mul_zero,add_zero]
  exact g.budget Y (s.trans (erase_subset ..))
end BK9.F.Quota

end

/-! ## Budget -/

section
open Finset
namespace BK9.F.Quota
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X : Finset (Finset V)} {Q : Finset V} {n : ℕ}
  {b : V → Finset ℕ}

theorem Regular.finish (g : Regular G b n X) (t : Tight G b n X) (ih : Solve V n X.card) :
    ∃ d, Fits G b n (cut X) d := by
  by_cases free : ∀ Q ∈ X, ∃ i ∈ Q, extra G b X Q i = 0
  · exact g.endgame g.off free
  push Not at free
  obtain ⟨Q,m,pos⟩ := free
  have p (i) (im : i ∈ Q) : 1 ≤ extra G b X Q i := Nat.one_le_iff_ne_zero.mpr (pos _ im)
  have cap := g.localEq _ m
  let S := Q.filter fun i => extra G b X Q i = 1
  have eq : S.card = 2 := by
    have e : S.card + incident G b X Q = 2*n := g.singles m p
    have := g.ord; omega
  obtain ⟨i,im,j,jm,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨iq,one⟩ := mem_filter.mp im
  obtain ⟨jq,two⟩ := mem_filter.mp jm
  obtain ⟨a,u⟩ := g.one m iq one
  by_cases e : G.Adj j a
  · have v : Sole G b X Q j a := ⟨two,u.2.1,e⟩
    have jp := g.pair m iq jq ne u v
    have as : (anchors G Q a).card = 2 := by rw [jp,card_pair ne]
    obtain ⟨k,kq,ks⟩ := exists_mem_notMem_of_card_lt_card (show S.card < Q.card by
      rw [(g.cl _ m).card_eq]; have := g.ord;omega)
    let T := anchors G (cut (X.erase Q)) k
    have ao : a ∉ T := by
      intro h
      have ka : k ∈ anchors G Q a := mem_anchors.mpr ⟨kq,(mem_anchors.mp h).2.symm⟩
      rw [jp] at ka
      exact ks (Hyper.pair_subset_of_mem im jm ka)
    have sz : T.card = 2 := by
      have l := p _ kq
      have r := g.max m kq
      have x : extra G b X Q k ≠ 1 := fun q => ks (mem_filter.mpr ⟨kq,q⟩)
      have e : extra G b X Q k = T.card := by
        rw [extra,g.off k (cut_mem m kq),card_empty,zero_add];rfl
      omega
    have lose (z) (zm : z ∈ T) : 1 ≤ degIn G Q z :=
      card_pos.mpr ⟨_,mem_anchors.mpr ⟨kq,(mem_anchors.mp zm).2.symm⟩⟩
    obtain ⟨c,f,d⟩ := g.fixStar ih m u.2.1 ao (by rw [sz];exact as.ge) lose
      (g.pay t m kq as ao Subset.rfl sz)
    apply g.restore m f p cap.le iq kq
    rw [u.lock]
    intro z zm h
    rw [mem_singleton.mp zm] at h
    rw [locked,g.off _ (cut_mem m kq),empty_union] at h
    obtain ⟨w,x,l⟩ := mem_image.mp h
    exact d _ x (mem_anchors.mp x).1 l
  obtain ⟨_,f,h⟩ := g.foil t ih m iq jq u two e
  exact g.restore m f p cap.le iq jq h

/-- C030 and the four-colour analogue in C032, with doubled edge counts. -/
theorem restore (g : Game G b n X) : ∃ c, Fits G b n (cut X) c := by
  suffices ∀ k, Solve V n k from this _ G b X (Nat.lt_succ_self _) g
  intro k
  induction k using Nat.strong_induction_on with
  | ind k step =>
    intro H _ B Y lt h
    have ih : Solve V n Y.card := step _ lt
    by_cases eq : ∃ Z ⊂ Y, Z.Nonempty ∧ load H B (cut Z) = rate n * Z.card
    · obtain ⟨Z,z,m,e⟩ := eq
      exact h.breakAt ih z m e.ge
    have t := h.strict eq
    by_cases lo : ∃ Q ∈ Y, incident H B Y Q < 2*(n-1)
    · obtain ⟨Q,q,d⟩ := lo
      exact h.sparseNode t ih q d
    push Not at lo
    obtain ⟨v,p⟩ := h.regular lo
    exact (show Regular H B n Y from ⟨h,v,p⟩).finish t ih
end BK9.F.Quota

end

/-! ## Sparse -/

section
open Finset
namespace BK9.F
open Reverse K6Free Quota
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y Z : Finset (Finset V)} {D Q A B : Finset V} {n : ℕ}
  {c : V → ℕ}

/-- A graph with nodes in X and a precoloured exterior D. All budgets
count internal edges twice and exterior links twice. -/
def expense (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) := e2 G (cut X) + 2 * links G (cut X) D

def Sparse (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) := ∀ Y ⊆ X, expense G (keep D X) Y ≤ 26 * Y.card

def Strict (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) := ∀ Y ⊆ X, Y.Nonempty → expense G (keep D X) Y < 26 * Y.card

def restoreCost (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (n : ℕ) (X : Finset (Finset V)) := ∀ Y ⊆ X, expense G D Y ≤ rate n * Y.card

def banned (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (c : V → ℕ) (i : V) :=
  (anchors G D i).image c

omit [DecidableRel G.Adj] in
theorem grouped (h : Nodes G D X) : Groups G 5 X := ⟨h.disj,fun _ m => (h _ m).2.1⟩

theorem load_le (c : V → ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (X : Finset (Finset V)) :
    load G (banned G D c) (cut X) ≤ expense G D X := by
  unfold load expense links banned degIn
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_le_sum fun _ _ => card_image_le)) _

theorem game (h : Groups G n X) (s : n = 4 ∨ n = 5) (d : Disjoint (cut X) D)
    (cap : ∀ i ∈ cut X, degIn G (cut X ∪ D) i ≤ n+1)
    (pay : restoreCost G D n X) (c : V → ℕ) : Game G (banned G D c) n X := by
  refine ⟨h,s,?_,fun Y k => (load_le ..).trans (pay Y k)⟩
  intro i im
  have t := cap i im
  rw [degIn_union d] at t
  exact (Nat.add_le_add_left card_image_le _).trans t

theorem fit_back {d : V → ℕ} (u : (∀ i ∈ D, c i < n) ∧
    (∀ i ∈ D, ∀ j ∈ D, G.Adj i j → c i ≠ c j))
    (h : Fits G (banned G D c) n A d) :
    ∃ f : V → ℕ, (∀ i ∈ D, f i = c i) ∧ (∀ i ∈ D ∪ A, f i < n) ∧
      ∀ i ∈ D ∪ A, ∀ j ∈ D ∪ A, G.Adj i j → f i ≠ f j := by
  have a : Fits G (fun _ => ∅) n D c := ⟨fun i m => ⟨u.1 _ m,notMem_empty _⟩,u.2⟩
  have eq : locked G (fun _ => ∅) D c = banned G D c := by funext i; simp [banned,locked]
  rw [← eq] at h
  have k := a.lock h
  exact ⟨_,fun i m => ite_eq_left m,fun i m => (k.1 i m).1,k.2⟩

theorem restore_fixed (h : Groups G n X) (s : n = 4 ∨ n = 5) (d : Disjoint (cut X) D)
    (cap : ∀ i ∈ cut X, degIn G (cut X ∪ D) i ≤ n+1) (pay : restoreCost G D n X)
    (c : V → ℕ) (lt : ∀ i ∈ D, c i < n) (proper : ∀ i ∈ D, ∀ j ∈ D, G.Adj i j → c i ≠ c j) :
    ∃ f : V → ℕ, (∀ i ∈ D, f i = c i) ∧ (∀ i ∈ D ∪ cut X, f i < n) ∧
      ∀ i ∈ D ∪ cut X, ∀ j ∈ D ∪ cut X, G.Adj i j → f i ≠ f j := by
  obtain ⟨_,k⟩ := Quota.restore (game h s d cap pay c)
  exact fit_back ⟨lt,proper⟩ k

theorem restore_nodes (h : Nodes G D X) (s : A ⊆ keep D X)
    (cap : ∀ i ∈ cut X, degIn G D i ≤ 6) (pay : restoreCost G A 5 X) (ok : ColOn G A 5) :
    ColOn G (A ∪ cut X) 5 := by
  obtain ⟨c,lt,e⟩ := ok
  obtain ⟨d,_,f,z⟩ := restore_fixed (grouped h) (.inr rfl)
    (disjoint_sdiff.mono_right s) (fun i m => (degIn_mono
      (union_subset h.sub (s.trans sdiff_subset)) i).trans (cap _ m)) pay c lt e
  exact ⟨d,f,z⟩

theorem Sparse.restore (h : Sparse G D X) (a : Nodes G D X) (s : A ⊆ keep D X)
    (cap : ∀ i ∈ cut X, degIn G D i ≤ 6) (ok : ColOn G A 5) :
    ColOn G (A ∪ cut X) 5 := by
  refine restore_nodes a s cap ?_ ok
  intro Y t
  have u := links_mono (G := G) (Subset.refl (cut Y)) s
  have e := h _ t
  unfold expense at *
  simp only [rate]
  omega
end BK9.F

end

/-! ## Dominate -/

section
/- Strengthen the verified Choice.domination by keeping the labels of X.
The enlargement already proves Y ⊆ Z. -/
open Finset
namespace BK9.F.Anchor
open Reverse Reverse.Choice
variable {V I : Type} [DecidableEq V] [DecidableEq I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset V} {p : V → I}
  {X T Y : Finset V} {J : Finset I} {i : I} {x v : V}

theorem grow (h : Trap G P p J X Y) (hno : ¬ ∃ T, Picks G P p (insert i J) T)
    (hi : i ∉ J) (hx : x ∈ P) (hl : p x ∈ insert i (Y.image p))
    (hn : ∀ a ∈ X ∪ Y, ¬ G.Adj a x) [Fintype V] :
    ∃ Z, Trap G P p J (insert x X) Z ∧ Y.card < Z.card ∧ Y ⊆ Z := by
  classical
  let F := univ.filter fun T => Picks G P p J T ∧ blocks G X T = Y
  have hF : F.Nonempty := by
    obtain ⟨T,hT⟩ := h.wit
    exact ⟨T,mem_filter.mpr ⟨mem_univ _,hT⟩⟩
  obtain ⟨T,ht,hm⟩ := exists_min_image F (fun R => (blocks G (insert x X) R).card) hF
  obtain ⟨hT,he⟩ := (mem_filter.mp ht).2
  let Z := blocks G (insert x X) T
  have hsub : Y ⊆ Z := he ▸ old_sub G X T x
  have clean : ∀ v ∈ Z, v ∈ Y ↔ ∃ a ∈ X, G.Adj a v := by
    intro v hv
    rw [← he,mem_blocks]
    exact and_iff_right (mem_blocks.mp hv).1
  have more : Y.card < Z.card := by
    by_contra! le
    have eq := eq_of_subset_of_card_le hsub le
    have free : ∀ a ∈ T, ¬ G.Adj x a := by
      intro a ha had
      have hay : a ∈ Y := eq.symm ▸ mem_blocks.mpr ⟨ha,x,mem_insert_self ..,had⟩
      exact hn a (mem_union_right _ hay) had.symm
    rcases mem_insert.mp hl with heq | hmem
    · exact hno ⟨_, by rw [← heq]; exact hT.add hx (heq ▸ hi) free⟩
    obtain ⟨a,ha,hax⟩ := mem_image.mp hmem
    have hat := (mem_blocks.mp (hsub ha)).1
    have hax' : x ≠ a := by
      rintro rfl
      obtain ⟨b,hb,had⟩ := (clean _ (hsub ha)).mp ha
      exact hn b (mem_union_left _ hb) had
    have hless : blocks G X (insert x (T.erase a)) ⊆ Y := by
      intro v hv
      obtain ⟨hv,b,hb,had⟩ := mem_blocks.mp hv
      rcases mem_insert.mp hv with rfl|hv
      · exact (hn b (mem_union_left _ hb) had).elim
      rw [← he]
      exact mem_blocks.mpr ⟨(mem_erase.mp hv).2,b,hb,had⟩
    have hh := (mem_blocks.mp (h.least _ (hT.replace hx hat hax.symm free) hless ha)).1
    exact (mem_insert.mp hh).elim (Ne.symm hax') (notMem_erase a T)
  refine ⟨Z,⟨insert_subset_iff.mpr ⟨hx,h.sub⟩,
    (card_insert_le ..).trans (Nat.succ_le_succ h.size |>.trans more),⟨T,hT,rfl⟩,?_⟩,more,hsub⟩
  intro R hR hs
  have old : blocks G X R ⊆ Y := by
    intro v hv
    exact (clean v (hs (old_sub G X R x hv))).mpr (mem_blocks.mp hv).2
  have er := Subset.antisymm old (h.least _ hR old)
  exact (eq_of_subset_of_card_le hs (hm R (mem_filter.mpr ⟨mem_univ _,hR,er⟩))).symm.subset

variable [Fintype V]

theorem dominate (hno : ¬ ∃ T, Picks G P p (insert i J) T)
    (hi : i ∉ J) (hyes : ∃ T, Picks G P p J T) :
    ∃ X Y, Trap G P p J X Y ∧ X.image p ⊆ insert i (Y.image p) ∧
      ∀ x ∈ P, p x ∈ insert i (Y.image p) → ∃ a ∈ X ∪ Y, G.Adj a x := by
  classical
  let F := univ.filter fun t : Finset V × Finset V => Trap G P p J t.1 t.2 ∧ t.1.image p ⊆ insert i (t.2.image p)
  obtain ⟨T,hT⟩ := hyes
  have h0 : Trap G P p J ∅ ∅ :=
    ⟨empty_subset _,le_rfl,⟨T,hT,by ext; simp⟩,fun _ _ _ => empty_subset _⟩
  obtain ⟨⟨X,Y⟩,ht,hm⟩ := exists_max_image F (fun t => t.2.card)
    ⟨(∅,∅), mem_filter.mpr ⟨mem_univ _,h0,by simp⟩⟩
  have h : Trap G P p J X Y := (mem_filter.mp ht).2.1
  have sub : X.image p ⊆ insert i (Y.image p) := (mem_filter.mp ht).2.2
  refine ⟨X,Y,h,sub,fun x hx hl => ?_⟩
  by_contra! hn
  obtain ⟨Z,hz,hc,s⟩ := grow h hno hi hx hl hn
  apply hc.not_ge
  apply hm (insert x X,Z)
  apply mem_filter.mpr
  refine ⟨mem_univ _,hz,?_⟩
  change (insert x X).image p ⊆ insert i (Z.image p)
  rw [image_insert]
  exact (insert_subset hl sub).trans (insert_subset_insert _ (image_subset_image s))

theorem witness (hno : ¬ ∃ T, Picks G P p J T) :
    ∃ K ⊆ J, K.Nonempty ∧ ∃ Z ⊆ P.filter (fun x => p x ∈ K), Z.card + 2 ≤ 2*K.card ∧
      ∀ x ∈ P, p x ∈ K → ∃ a ∈ Z, G.Adj a x := by
  induction J using Finset.induction_on with
  | empty => exact (hno ⟨∅,empty_subset _,by simp,by simp,by simp⟩).elim
  | @insert i J hi ih =>
    by_cases yes : ∃ T, Picks G P p J T
    · obtain ⟨X,Y,h,sub,d⟩ := dominate hno hi yes
      obtain ⟨T,t,e⟩ := h.wit
      have yt : Y ⊆ T := by rw [← e];exact filter_subset _ _
      have yj : Y.image p ⊆ J := t.labels ▸ image_subset_image yt
      have count : (Y.image p).card = Y.card :=
        card_image_of_injOn (fun _ ha _ hb => t.inj (yt ha) (yt hb))
      refine ⟨insert i (Y.image p),insert_subset_insert _ yj,insert_nonempty ..,X ∪ Y,?_,?_,d⟩
      · intro x m
        rcases mem_union.mp m with k|k
        · exact mem_filter.mpr ⟨h.sub k,sub (mem_image_of_mem _ k)⟩
        exact mem_filter.mpr ⟨t.sub (yt k),mem_insert_of_mem (mem_image_of_mem _ k)⟩
      rw [card_insert_of_notMem (fun k => hi (yj k)),count]
      have := card_union_le X Y
      have := h.size
      omega
    obtain ⟨K,s,k,r⟩ := ih yes
    exact ⟨K,s.trans (subset_insert ..),k,r⟩
end BK9.F.Anchor

end

/-! ## Peak -/

section
open Finset
namespace BK9.F.Anchor
open Reverse Reverse.Choice K6Free Quota
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y W U : Finset (Finset V)} {D Q R A B T Z : Finset V} {z i j : V} {c : V → ℕ} {a : ℕ}

def profit (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (z : V)
    (X : Finset (Finset V)) : ℤ :=
  (expense G D X : ℤ) + 2 * degIn G (cut X) z - 28 * X.card

structure Peak (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (z : V)
    (X : Finset (Finset V)) : Prop extends Groups G 5 X where
  cap : ∀ i ∈ cut X, degIn G (cut X) i ≤ 6
  lim : degIn G (cut X) z ≤ 6
  few : ∀ Q ∈ X, degIn G Q z ≤ 3
  once : ∀ Q ∈ X, ∀ R ∈ X, degIn G Q z = 3 → degIn G R z = 3 → Q = R
  bound : ∀ Y ⊆ X, Y.Nonempty → expense G D Y < 26 * Y.card
  pos : 0 < profit G D z X
  best : ∀ Y ⊂ X, profit G D z Y < profit G D z X

theorem deg_sum (g : Groups G 5 X) (z : V) :
    degIn G (cut X) z = ∑ Q ∈ X, degIn G Q z := by
  simp only [degIn,anchors,card_filter]
  exact sum_biUnion g.dis

omit [DecidableRel G.Adj] in
theorem cut_size (g : Groups G 5 X) : (cut X).card = 5*X.card := by
  rw [cut,card_biUnion g.dis]
  rw [sum_congr (s₂ := X) rfl (show ∀ Q ∈ X, (id Q).card = 5 from
    fun _ m => (g.cl _ m).card_eq),sum_const,smul_eq_mul,Nat.mul_comm]

theorem Peak.t (h : Peak G D z X) (s : Y ⊆ X) :
    degIn G (cut Y) z ≤ Y.card+3 ∧ (Y.card ≤ 1 → degIn G (cut Y) z ≤ 3) := by
  have u := (degIn_mono (G := G) (cut_sub s) z).trans h.lim
  by_cases l : 3 ≤ Y.card
  · omega
  by_cases m : 2 = Y.card
  · obtain ⟨Q,R,ne,rfl⟩ := card_eq_two.mp m.symm
    have q := s (mem_insert_self ..)
    have r := s (mem_insert_of_mem (mem_singleton_self _))
    rw [deg_sum (h.toGroups.mono s),sum_insert (by simpa using ne),sum_singleton]
    have n := h.once _ q _ r
    have := h.few _ q
    have := h.few _ r
    by_cases eq : degIn G Q z = 3
    · have : degIn G R z ≠ 3 := fun b => ne (n eq b)
      omega
    omega
  by_cases e : Y.Nonempty
  · obtain ⟨Q,rfl⟩ := card_eq_one.mp (show Y.card = 1 by have := card_pos.mpr e;omega)
    have := h.few _ (s (mem_singleton_self _))
    rw [deg_sum (h.toGroups.mono s),sum_singleton]
    omega
  rw [not_nonempty_iff_eq_empty.mp e]
  simp [cut,degIn,anchors]

theorem Peak.spend (h : Peak G D z X) (s : Y ⊆ X) (m : Y.Nonempty) :
    e2 G (cut Y) + 2*links G (cut Y) D + 2 ≤ 26*Y.card := by
  have := h.bound _ s m
  obtain ⟨_,eq⟩ := Quota.even_edges G (cut Y)
  unfold expense at *
  omega

theorem Peak.many (h : Peak G D z X) : X.card+2 ≤ degIn G (cut X) z := by
  have p := h.pos
  have m : X.Nonempty := by
    by_contra! k
    subst X
    simp [profit,expense,e2,links,cut,degIn,anchors] at p
  have := h.spend (Subset.refl _) m
  obtain ⟨_,eq⟩ := Quota.even_edges G (cut X)
  unfold profit expense at p
  omega

theorem Peak.unit (h : Peak G D z X) (m : Q ∈ X) :
    23 ≤ links G Q (cut X) + degIn G Q z := by
  have b := h.spend (singleton_subset_iff.mpr m) (singleton_nonempty _)
  have eq : cut {Q} = Q := by simp [cut]
  rw [eq,five_edges (h.cl _ m),card_singleton] at b
  have n := h.best _ (erase_ssubset m)
  have d := h.drop m
  have card := card_erase_add_one m
  have t : links G Q Q = 20 := five_edges (h.cl _ m)
  suffices 23 ≤ links G Q (Q ∪ cut (X.erase Q)) + degIn G Q z by rwa [cut_drop m]
  rw [links_union _ _ d,t]
  unfold profit expense at n
  rw [cut_drop m,edges_join G d,degIn_union d,links_symm G (Q ∪ _) D,links_union G _ d,
    links_symm G D Q,links_symm G D _,five_edges (h.cl _ m)] at n
  obtain ⟨_,eq'⟩ := Quota.even_edges G (cut (X.erase Q))
  omega

theorem Peak.each (h : Peak G D z X) (s : Y ⊆ X) :
    23*Y.card ≤ links G (cut Y) (cut X) + degIn G (cut Y) z := by
  have b := sum_le_sum fun Q m => h.unit (s (x := Q) m)
  rw [sum_const,smul_eq_mul,Nat.mul_comm,sum_add_distrib] at b
  have t : links G (cut Y) (cut X) = ∑ Q ∈ Y, links G Q (cut X) := sum_biUnion (h.toGroups.mono s).dis
  rwa [t,deg_sum (h.toGroups.mono s)]

theorem Peak.boundary (h : Peak G D z X) : links G (cut X) D ≤ 2*X.card := by
  have m : X.Nonempty := by
    by_contra! k
    have := h.many
    simp [k,cut,degIn,anchors] at this
  have u := h.each (Subset.refl _)
  change 23*X.card ≤ e2 G (cut X) + _ at u
  have := h.spend (Subset.refl _) m
  have := (h.t (Subset.refl _)).1
  omega
end BK9.F.Anchor

end

/-! ## Dense -/

section
open Finset
namespace BK9.F.Anchor
open Reverse Reverse.Choice K6Free Quota
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y W U : Finset (Finset V)} {D Q R A B T Z : Finset V} {z i j : V} {c : V → ℕ} {a : ℕ}

def Dense (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (W : Finset (Finset V)) : Prop :=
  degIn G (cut W) z = W.card+3 ∧ 26*W.card ≤ e2 G (cut W)+6

theorem Peak.big (h : Peak G D z X) (s : W ⊆ X) (b : Dense G z W) : 2 ≤ W.card := by
  by_contra! k
  by_cases e : W = ∅
  · have := b.1
    simp [e,cut,degIn,anchors] at this
  have := (h.t s).2 (by omega)
  have := card_pos.mpr (ne_empty_iff_nonempty.mp e)
  have := b.1
  omega

theorem Peak.chain (h : Peak G D z X) (s : W ⊆ X) (b : Dense G z W)
    (t : U ⊆ X) (d : Dense G z U) (c : U.card ≤ W.card) : U ⊆ W := by
  have u := union_subset s t
  have p : W ∩ U ⊆ X := inter_subset_left.trans s
  have add : degIn G (cut (W ∪ U)) z + degIn G (cut (W ∩ U)) z =
      degIn G (cut W) z + degIn G (cut U) z := by
    rw [deg_sum (h.toGroups.mono u),deg_sum (h.toGroups.mono p),
      deg_sum (h.toGroups.mono s),deg_sum (h.toGroups.mono t),sum_union_inter]
  have le := (degIn_mono (G := G) (cut_sub u) z).trans h.lim
  have card := card_union_add_card_inter W U
  have := (h.t p).1
  have := (h.t p).2
  have := (h.t u).1
  have := b.1
  have := d.1
  have ne := h.big t d
  by_contra k
  have lt := card_lt_card (show W ⊂ W ∪ U from ⟨subset_union_left,
    fun j => k (subset_union_right.trans j)⟩)
  omega

theorem Peak.save (h : Peak G D z X) (s : W ⊆ X) (b : Dense G z W) :
    links G (cut X) D + links G (cut W) D ≤ 2*X.card := by
  have big := h.big s b
  have m := card_pos.mp (show 0 < W.card by omega)
  have := h.spend s m
  have := h.spend (Subset.refl X) (m.mono s)
  have := b.1
  have := b.2
  have := (h.t (Subset.refl _)).1
  have := card_sdiff_add_card_eq_card s
  have t := h.each (show X \ W ⊆ X from sdiff_subset)
  have d := h.split s
  have n := degIn_union (G := G) d z
  rw [← cut_add,union_sdiff_of_subset s] at n
  have e : e2 G (cut X) = links G (cut X) (cut W) + links G (cut (X \ W)) (cut X) := by
    have q := links_union G (cut X) d
    rw [← cut_add,union_sdiff_of_subset s,links_symm G _ (cut (X \ W))] at q
    exact q
  have w : e2 G (cut W) ≤ links G (cut X) (cut W) :=
    links_mono G (cut_sub s) (Subset.refl _)
  omega
end BK9.F.Anchor

end

/-! ## Crossing -/

section
open Finset
namespace BK9.F.Anchor
open Reverse Reverse.Choice K6Free Quota
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y W U : Finset (Finset V)} {D Q R A B T Z : Finset V} {z i j : V} {c : V → ℕ} {a : ℕ}

variable {p : V → Finset V}

def Marked (X : Finset (Finset V)) (p : V → Finset V) : Prop :=
  ∀ Q ∈ X, ∀ i ∈ Q, p i = Q

omit [DecidableRel G.Adj] in
theorem labels (g : Groups G 5 X) : ∃ p, Marked X p := by
  have one : ∀ i, ∃ Q, ∀ R ∈ X, i ∈ R → Q = R := by
    intro i
    by_cases m : i ∈ cut X
    · obtain ⟨Q,q,k⟩ := mem_cut.mp m
      exact ⟨Q,fun R r j => by_contra fun ne => disjoint_left.mp (g.dis q r ne) k j⟩
    exact ⟨∅,fun R r j => (m (cut_mem r j)).elim⟩
  choose p hp using one
  exact ⟨p,fun Q q i k => hp i Q q k⟩

omit [DecidableEq V] in
theorem Marked.mono (l : Marked X p) (s : Y ⊆ X) : Marked Y p := fun _ m => l _ (s m)

theorem Marked.at_mem (l : Marked X p) (m : i ∈ cut X) :
    p i ∈ X ∧ i ∈ p i := by
  obtain ⟨Q,q,k⟩ := mem_cut.mp m
  rw [l _ q _ k]
  exact ⟨q,k⟩

def cross (G : SimpleGraph V) (p : V → Finset V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ p i ≠ p j
  symm := ⟨fun _ _ m => ⟨m.1.symm,m.2.symm⟩⟩
  loopless := ⟨fun _ m => m.2 rfl⟩

instance (p : V → Finset V) : DecidableRel (cross G p).Adj :=
  fun i j => inferInstanceAs (Decidable (G.Adj i j ∧ p i ≠ p j))

theorem Marked.external (l : Marked X p) (g : Groups G 5 X) (m : i ∈ cut X) :
    degIn (cross G p) (cut X) i + 4 = degIn G (cut X) i := by
  obtain ⟨q,k⟩ := l.at_mem m
  have eq : anchors (cross G p) (cut X) i = anchors G (cut X \ p i) i := by
    ext j
    simp only [mem_anchors,mem_sdiff]
    constructor
    · rintro ⟨jm,e,n⟩
      exact ⟨⟨jm,fun u => n (l _ q _ u).symm⟩,e⟩
    rintro ⟨⟨jm,u⟩,e⟩
    exact ⟨jm,e,fun eq => u (eq.symm ▸ (l.at_mem jm).2)⟩
  have a := clique_deg (g.cl _ q) k
  have d := degIn_union (G := G) (show Disjoint (p i) (cut X \ p i) from disjoint_sdiff) i
  rw [union_sdiff_of_subset (cut_mem q)] at d
  unfold degIn at *
  rw [eq]
  omega

theorem Marked.cost (l : Marked X p) (g : Groups G 5 X) :
    e2 (cross G p) (cut X) + 20*X.card = e2 G (cut X) := by
  have e := sum_congr (s₂ := cut X) rfl fun i m => l.external g m
  rw [sum_add_distrib,sum_const,smul_eq_mul,cut_size g] at e
  unfold e2
  omega

theorem cover_count (d : Z ⊆ T) (s : T ⊆ A)
    (dom : ∀ i ∈ T, ∃ j ∈ Z, G.Adj j i)
    (cap : ∀ i ∈ Z, degIn G A i ≤ 2) :
    T.card ≤ 2*Z.card ∧ 2*T.card ≤ e2 G A + Z.card := by
  have aux (B) (u : B ⊆ T) : B.card ≤ links G B Z := by
    calc
      _ = ∑ _i ∈ B, 1 := by simp
      _ ≤ _ := sum_le_sum fun i m => by
        obtain ⟨j,jm,e⟩ := dom i (u m)
        exact card_pos.mpr ⟨j,mem_anchors.mpr ⟨jm,e.symm⟩⟩
  have main := aux T (Subset.refl _)
  rw [links_symm] at main
  have upper : links G Z A ≤ 2*Z.card := by
    simpa [links,Nat.mul_comm] using sum_le_sum cap
  have lower := main.trans (links_mono G (Subset.refl _) s)
  have add := (aux (T \ Z) sdiff_subset).trans (links_mono G (Subset.refl _) (d.trans s))
  have back := links_mono G s (Subset.refl A)
  have eq : links G T A = links G Z A + links G (T \ Z) A := by
    have a := links_union G A (show Disjoint Z (T \ Z) from disjoint_sdiff)
    rw [union_sdiff_of_subset d,links_symm,links_symm G A Z,links_symm G A _] at a
    exact a
  have := card_sdiff_add_card_eq_card d
  change links G T A ≤ e2 G A at back
  omega
end BK9.F.Anchor

end

/-! ## Strike -/

section
open Finset
namespace BK9.F.Anchor
open Reverse Reverse.Choice K6Free Quota
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y W U : Finset (Finset V)} {D Q R A B T Z : Finset V} {z i j : V} {c : V → ℕ} {a : ℕ}

def hit (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (c : V → ℕ)
    (X : Finset (Finset V)) (a : ℕ) := ((cut X).filter fun i => a ∈ banned G D c i).card

def free (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (c : V → ℕ)
    (z : V) (X : Finset (Finset V)) (a : ℕ) :=
  (cut X).filter fun i => ¬ G.Adj z i ∧ a ∉ banned G D c i

theorem hit_mono (s : W ⊆ X) : hit G D c W a ≤ hit G D c X a :=
  card_le_card (filter_subset_filter _ (cut_sub s))

theorem hit_sum (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (c : V → ℕ)
    (X : Finset (Finset V)) (C : Finset ℕ) : ∑ a ∈ C, hit G D c X a ≤ links G (cut X) D := by
  simp only [hit,card_filter]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← card_filter]
  exact (card_le_card (show C.filter (fun a => a ∈ banned G D c i) ⊆ banned G D c i from
    fun _ h => (mem_filter.mp h).2)).trans card_image_le

theorem free_size (g : Groups G 5 X) :
    5*X.card ≤ (free G D c z X a).card + degIn G (cut X) z + hit G D c X a := by
  have sub : cut X ⊆ free G D c z X a ∪ anchors G (cut X) z ∪
      ((cut X).filter fun i => a ∈ banned G D c i) := by
    intro i m
    by_cases h : G.Adj z i
    · exact mem_union_left _ (mem_union_right _ (mem_anchors.mpr ⟨m,h⟩))
    by_cases n : a ∈ banned G D c i
    · exact mem_union_right _ (mem_filter.mpr ⟨m,n⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨m,h,n⟩))
  rw [← cut_size g]
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))

theorem Peak.failed [Fintype V] {p : V → Finset V} (h : Peak G D z X)
    (l : Marked X p) (b : hit G D c X a ≤ 1)
    (no : ¬ ∃ T, Picks (cross G p) (free G D c z X a) p X T) :
    ∃ W ⊆ X, Dense G z W ∧ hit G D c W a = 1 := by
  obtain ⟨W,s,_,Z,sub,n,dom⟩ := witness no
  have g := h.toGroups.mono s
  have m := l.mono s
  have d : Z ⊆ free G D c z W a := by
    intro i k
    obtain ⟨im,q⟩ := mem_filter.mp (sub k)
    obtain ⟨j,r⟩ := mem_filter.mp im
    exact mem_filter.mpr ⟨cut_mem q (l.at_mem j).2,r⟩
  have e : free G D c z W a ⊆ cut W := filter_subset _ _
  have y := cut_sub s
  have f := cover_count (G := cross G p) d e (fun i k => by
    obtain ⟨t,r⟩ := mem_filter.mp k
    exact dom i (mem_filter.mpr ⟨y t,r⟩) (m.at_mem t).1) (fun i k => by
      have j := e (d k)
      have := m.external g j
      have := (degIn_mono (G := G) y i).trans (h.cap _ (y j))
      omega)
  have := free_size (c := c) (D := D) (z := z) (a := a) g
  have := (hit_mono s).trans b
  have := (h.t s).1
  have := m.cost g
  exact ⟨W,s,⟨by omega,by omega⟩,by omega⟩

theorem Peak.good {C : Finset ℕ} (h : Peak G D z X) (c : V → ℕ) (lt : X.card < C.card) :
    ∃ a ∈ C, hit G D c X a ≤ 1 ∧ ∀ W ⊆ X, Dense G z W → hit G D c W a = 0 := by
  classical
  let F := X.powerset.filter (Dense G z)
  have u := hit_sum G D c X C
  by_cases k : F.Nonempty
  · obtain ⟨W,r,m⟩ := exists_max_image F Finset.card k
    obtain ⟨s,d⟩ := mem_filter.mp r
    replace s := mem_powerset.mp s
    have v := hit_sum G D c W C
    have := h.save s d
    have choose : ∃ a ∈ C, hit G D c X a + hit G D c W a ≤ 1 := by
      by_contra! high
      have b := sum_le_sum fun a m => Nat.succ_le_of_lt (high a m)
      rw [sum_const,smul_eq_mul,sum_add_distrib] at b
      omega
    obtain ⟨a,j,q⟩ := choose
    have := hit_mono (G := G) (D := D) (c := c) (a := a) s
    refine ⟨a,j,by omega,fun U t e => ?_⟩
    have ne := h.chain s d t e (m U (mem_filter.mpr ⟨mem_powerset.mpr t,e⟩))
    exact Nat.eq_zero_of_le_zero ((hit_mono ne).trans (by omega))
  have choose : ∃ a ∈ C, hit G D c X a ≤ 1 := by
    by_contra! high
    have b := sum_le_sum fun a m => Nat.succ_le_of_lt (high a m)
    rw [sum_const,smul_eq_mul] at b
    have := h.boundary
    omega
  obtain ⟨a,j,q⟩ := choose
  exact ⟨a,j,q,fun W t e => (k ⟨W,mem_filter.mpr ⟨mem_powerset.mpr t,e⟩⟩).elim⟩
end BK9.F.Anchor

end

/-! ## Represent -/

section
open Finset
namespace BK9.F.Anchor
open Reverse Reverse.Choice K6Free Quota
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y W U : Finset (Finset V)} {D Q R A B T Z : Finset V} {z i j : V} {c : V → ℕ} {a : ℕ}

structure Representatives (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (c : V → ℕ)
    (z : V) (X : Finset (Finset V)) (a : ℕ) (T : Finset V) : Prop where
  sub : T ⊆ cut X
  independent : ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj i j
  miss : ∀ i ∈ T, ¬ G.Adj z i
  allowed : ∀ i ∈ T, a ∉ banned G D c i
  unique : ∀ Q ∈ X, (Q ∩ T).card = 1

theorem Peak.reps [Fintype V] {C : Finset ℕ} (h : Peak G D z X) (c : V → ℕ)
    (lt : X.card < C.card) : ∃ a ∈ C, ∃ T, Representatives G D c z X a T := by
  obtain ⟨p,l⟩ := labels h.toGroups
  obtain ⟨a,m,b,k⟩ := h.good c lt
  have pick : ∃ T, Picks (cross G p) (free G D c z X a) p X T := by
    by_contra no
    obtain ⟨W,s,d,e⟩ := h.failed l b no
    exact Nat.zero_ne_one ((k W s d).symm.trans e)
  obtain ⟨T,r⟩ := pick
  have sub : T ⊆ cut X := r.sub.trans (filter_subset _ _)
  refine ⟨a,m,T,sub,?_,fun i j => (mem_filter.mp (r.sub j)).2.1,
    fun i j => (mem_filter.mp (r.sub j)).2.2,?_⟩
  · intro i u j v e
    exact r.ind _ u _ v ⟨e,fun t => e.ne (r.inj u v t)⟩
  intro Q q
  have y := q
  rw [← r.labels] at y
  obtain ⟨i,u,t⟩ := mem_image.mp y
  apply card_eq_one.mpr
  refine ⟨i,?_⟩
  ext j
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨jm,jt⟩
    exact r.inj jt u ((l _ q _ jm).trans t.symm)
  rintro rfl
  exact ⟨t ▸ (l.at_mem (sub u)).2,u⟩

def shrink (T : Finset V) (X : Finset (Finset V)) := X.image fun Q => Q \ T

theorem cut_shrink (T : Finset V) (X : Finset (Finset V)) : cut (shrink T X) = cut X \ T := by
  ext i
  simp only [mem_cut,shrink,mem_image,mem_sdiff]
  constructor
  · rintro ⟨_,⟨Q,m,rfl⟩,k⟩
    obtain ⟨q,n⟩ := mem_sdiff.mp k
    exact ⟨⟨Q,m,q⟩,n⟩
  rintro ⟨⟨Q,m,q⟩,n⟩
  exact ⟨_,⟨Q,m,rfl⟩,mem_sdiff.mpr ⟨q,n⟩⟩

theorem Representatives.four (r : Representatives G D c z X a T) (g : Groups G 5 X)
    (q : Q ∈ X) : G.IsNClique 4 (Q \ T) := by
  refine ⟨fun i u j v n => (g.cl _ q).isClique (sdiff_subset u) (sdiff_subset v) n,?_⟩
  have := card_sdiff_add_card_inter Q T
  rw [r.unique _ q,(g.cl _ q).card_eq] at this
  omega

theorem Representatives.groups (r : Representatives G D c z X a T) (g : Groups G 5 X) :
    Groups G 4 (shrink T X) := by
  constructor
  · intro Q m R n ne
    obtain ⟨P,u,rfl⟩ := mem_image.mp m
    obtain ⟨S,v,rfl⟩ := mem_image.mp n
    exact (g.dis u v (fun eq => ne (by rw [eq]))).mono sdiff_subset sdiff_subset
  intro Q m
  obtain ⟨P,u,rfl⟩ := mem_image.mp m
  exact r.four g u

theorem Representatives.recover (r : Representatives G D c z X a T) (g : Groups G 5 X)
    (s : Y ⊆ shrink T X) :
    ∃ W ⊆ X, Y = shrink T W ∧ W.card = Y.card := by
  let W := X.filter fun Q => Q \ T ∈ Y
  have u : W ⊆ X := filter_subset _ _
  have eq : Y = shrink T W := by
    ext R
    constructor
    · intro m
      obtain ⟨Q,j,rfl⟩ := mem_image.mp (s m)
      exact mem_image.mpr ⟨Q,mem_filter.mpr ⟨j,m⟩,rfl⟩
    intro m
    obtain ⟨Q,j,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp j).2
  refine ⟨W,u,eq,?_⟩
  rw [eq]
  symm
  apply card_image_of_injOn
  intro P j R k he
  obtain ⟨i,v⟩ := card_pos.mp (show 0 < (P \ T).card by rw [(r.four g (u j)).card_eq];decide)
  change P \ T = R \ T at he
  have w : i ∈ R \ T := he ▸ v
  exact by_contra fun ne => disjoint_left.mp (g.dis (u j) (u k) ne) (sdiff_subset v) (sdiff_subset w)
end BK9.F.Anchor

end

/-! ## Reduce -/

section
open Finset
namespace BK9.F.Anchor
open Reverse Reverse.Choice K6Free Quota
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y W U : Finset (Finset V)} {D Q R A B T Z : Finset V} {z i j : V} {c : V → ℕ} {a : ℕ}

theorem Representatives.drop_degree (r : Representatives G D c z X a T) (g : Groups G 5 X)
    (m : i ∈ cut X \ T) :
    degIn G (cut X \ T) i + 1 ≤ degIn G (cut X) i := by
  obtain ⟨u,n⟩ := mem_sdiff.mp m
  obtain ⟨Q,q,v⟩ := mem_cut.mp u
  obtain ⟨j,e⟩ := card_eq_one.mp (r.unique _ q)
  obtain ⟨k,t⟩ := mem_inter.mp (show j ∈ Q ∩ T by rw [e];simp)
  have one : 0 < degIn G T i :=
    card_pos.mpr ⟨j,mem_anchors.mpr ⟨t,(g.cl _ q).isClique v k fun y => n (y ▸ t)⟩⟩
  have d := degIn_union (G := G) (show Disjoint T (cut X \ T) from disjoint_sdiff) i
  rw [union_sdiff_of_subset r.sub] at d
  omega

theorem Representatives.drop_cost (r : Representatives G D c z X a T) (g : Groups G 5 X)
    (s : W ⊆ X) : e2 G (cut W \ T) + 8*W.card ≤ e2 G (cut W) := by
  have d : Disjoint (cut W \ T) (cut W ∩ T) := sdiff_disjoint.mono_right inter_subset_right
  have u : (cut W \ T) ∪ (cut W ∩ T) = cut W := by ext; simp
  have b (Q) (q : Q ∈ W) : 4 ≤ links G (Q ∩ T) (cut W \ T) := by
    obtain ⟨j,e⟩ := card_eq_one.mp (r.unique _ (s q))
    obtain ⟨k,t⟩ := mem_inter.mp (show j ∈ Q ∩ T by rw [e];simp)
    have sub : Q \ T ⊆ anchors G (cut W \ T) j := by
      intro v m
      obtain ⟨p,n⟩ := mem_sdiff.mp m
      exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨cut_mem q p,n⟩,
        (g.cl _ (s q)).isClique k p (fun h => n (h ▸ t))⟩
    rw [e,links,sum_singleton]
    exact (r.four g (s q)).card_eq.symm.le.trans (card_le_card sub)
  have t : links G (cut W ∩ T) (cut W \ T) = ∑ Q ∈ W, links G (Q ∩ T) (cut W \ T) := by
    have p : (W : Set (Finset V)).PairwiseDisjoint fun Q => Q ∩ T :=
      fun _ q _ l n => (g.dis (s q) (s l) n).mono inter_subset_left inter_subset_left
    have eq : cut W ∩ T = W.biUnion fun Q => Q ∩ T := by
      ext i
      simp only [mem_inter,mem_cut,mem_biUnion]
      exact ⟨fun ⟨⟨Q,h,j⟩,k⟩ => ⟨Q,h,j,k⟩,fun ⟨Q,h,j,k⟩ => ⟨⟨Q,h,j⟩,k⟩⟩
    rw [eq]
    exact sum_biUnion p
  have le := sum_le_sum b
  rw [sum_const,smul_eq_mul,← t] at le
  have e := edges_join G d
  rw [u,links_symm] at e
  omega

theorem Representatives.pay (r : Representatives G D c z X a T) (h : Peak G D z X) :
    restoreCost G D 4 (shrink T X) := by
  intro Y s
  obtain ⟨W,u,rfl,e⟩ := r.recover h.toGroups s
  by_cases k : W.Nonempty
  · have := h.spend u k
    have := r.drop_cost h.toGroups u
    have := links_mono G (show cut W \ T ⊆ cut W from sdiff_subset) (Subset.refl D)
    rw [expense,cut_shrink,← e]
    simp only [rate]
    omega
  simp [not_nonempty_iff_eq_empty.mp k,shrink,expense,cut,e2,links]
end BK9.F.Anchor

end

/-! ## Repaint -/

section
open Finset
namespace BK9.F.Anchor
open Reverse Reverse.Choice K6Free Quota
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y W U : Finset (Finset V)} {D Q R A B T Z : Finset V} {z i j : V} {c : V → ℕ} {a : ℕ}

theorem Representatives.finish (r : Representatives G D c z X a T) (h : Peak G D z X)
    (cap : ∀ i ∈ cut X, degIn G (cut X ∪ D) i ≤ 6) (d : Disjoint (cut X) D)
    (ok : Fits G (fun _ => ∅) 5 D c) (small : a < 5) (no : a ∉ banned G D c z) :
    ColOn G (D ∪ insert z (cut X)) 5 := by
  let f := Equiv.swap a 4
  have cap' (i) (m : i ∈ cut (shrink T X)) :
      degIn G (cut (shrink T X) ∪ D) i ≤ 4+1 := by
    rw [cut_shrink] at m ⊢
    have x := cap i (sdiff_subset m)
    rw [degIn_union d] at x
    rw [degIn_union (d.mono_left sdiff_subset)]
    have := r.drop_degree h.toGroups m
    omega
  have d' : Disjoint (cut (shrink T X)) D := by
    rw [cut_shrink]
    exact d.mono_left sdiff_subset
  obtain ⟨u,k⟩ := Quota.restore
    (game (r.groups h.toGroups) (.inl rfl) d' cap' (r.pay h) (f ∘ c))
  rw [cut_shrink] at k
  have low : Fits G (banned G D c) 5 (cut X \ T) (f ∘ u) := by
    refine ⟨?_,fun i m j n e t => k.2 i m j n e (f.injective t)⟩
    intro i m
    obtain ⟨l,n⟩ := k.1 i m
    constructor
    · simp only [Function.comp_apply,f,Equiv.swap_apply_def]
      split_ifs <;> omega
    intro hit
    obtain ⟨j,jm,t⟩ := mem_image.mp hit
    apply n
    refine mem_image.mpr ⟨j,jm,?_⟩
    rw [Function.comp_apply,t,Function.comp_apply]
    exact Equiv.swap_apply_self ..
  have up : Fits G (locked G (banned G D c) (cut X \ T) (f ∘ u)) 5 (insert z T) (fun _ => a) := by
    constructor
    · intro i m
      refine ⟨small,?_⟩
      intro hit
      rcases mem_union.mp hit with b|b
      · rcases mem_insert.mp m with rfl|t
        · exact no b
        exact r.allowed _ t b
      obtain ⟨j,jm,t⟩ := mem_image.mp b
      have e : u j = 4 := f.injective (t.trans (Equiv.swap_apply_right a 4).symm)
      exact (k.1 _ (mem_anchors.mp jm).1).1.ne e
    intro i m j n e
    exfalso
    rcases mem_insert.mp m with rfl|v <;> rcases mem_insert.mp n with rfl|w
    · exact e.ne rfl
    · exact r.miss _ w e
    · exact r.miss _ v e.symm
    exact r.independent _ v _ w e
  have all := low.lock up
  rw [union_insert,sdiff_union_of_subset r.sub] at all
  obtain ⟨v,_,w,t⟩ := fit_back ⟨fun i m => (ok.1 _ m).1,ok.2⟩ all
  exact ⟨v,w,t⟩

theorem Peak.extend [Fintype V] (h : Peak G D z X)
    (cap : ∀ i ∈ cut X, degIn G (cut X ∪ D) i ≤ 6) (d : Disjoint (cut X) D)
    (zc : degIn G (cut X ∪ D) z ≤ 6) (ok : ColOn G D 5) :
    ColOn G (D ∪ insert z (cut X)) 5 := by
  obtain ⟨c,w,v⟩ := ok
  let C := range 5 \ banned G D c z
  have lt : X.card < C.card := by
    have u : (banned G D c z).card ≤ degIn G D z := card_image_le
    have e := le_card_sdiff (banned G D c z) (range 5)
    rw [card_range] at e
    rw [degIn_union d] at zc
    have := h.many
    unfold C
    omega
  obtain ⟨a,m,T,r⟩ := h.reps c lt
  obtain ⟨u,n⟩ := mem_sdiff.mp m
  exact r.finish h cap d ⟨fun i j => ⟨w _ j,notMem_empty _⟩,v⟩ (mem_range.mp u) n
end BK9.F.Anchor

end

/-! ## Cohort -/

section
open Finset
namespace BK9.F.Anchor
open Reverse Reverse.Choice K6Free Quota
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y W U : Finset (Finset V)} {D Q R A B T Z : Finset V} {z i j : V} {c : V → ℕ} {a : ℕ}

theorem extra (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (n : z ∉ D) :
    links G A (insert z D) = links G A D + degIn G A z := by
  rw [links_symm,links_symm G A D]
  unfold links
  rw [sum_insert n,Nat.add_comm]

theorem paid (g : Groups G 5 X) (s : Y ⊆ X) (d : Disjoint (cut X) D) (n : z ∉ D)
    (o : z ∉ cut X) (maxi : ∀ W ⊆ X, profit G D z W ≤ profit G D z Y) :
    restoreCost G (D ∪ insert z (cut Y)) 5 (X \ Y) := by
  intro W t
  have u := t.trans sdiff_subset
  have a := maxi (W ∪ Y) (union_subset u s)
  have h : Disjoint W Y := sdiff_disjoint.mono_left t
  have k := (g.split s).symm.mono_left (cut_sub t)
  have f := (d.mono_left (cut_sub s)).symm
  unfold profit expense at *
  rw [cut_add,edges_join G k,degIn_union k,card_union_of_disjoint h,links_symm G (_ ∪ _) D,
    links_union G _ k,links_symm G D (cut W),links_symm G D (cut Y)] at a
  rw [union_insert,extra G _ (show z ∉ D ∪ cut Y from notMem_union.mpr
    ⟨n,fun m => o (cut_sub s m)⟩),links_union G _ f]
  simp only [rate]
  omega

theorem optimal (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (z : V)
    (X : Finset (Finset V)) :
    ∃ Y ⊆ X, (∀ W ⊆ X, profit G D z W ≤ profit G D z Y) ∧
      (∀ W ⊂ Y, profit G D z W < profit G D z Y) := by
  obtain ⟨Z,m,h⟩ := exists_max_image X.powerset (profit G D z) (powerset_nonempty X)
  let F := X.powerset.filter fun Y => profit G D z Y = profit G D z Z
  obtain ⟨Y,q,k⟩ := exists_min_image F Finset.card ⟨Z,mem_filter.mpr ⟨m,rfl⟩⟩
  obtain ⟨s,e⟩ := mem_filter.mp q
  refine ⟨Y,mem_powerset.mp s,fun W u => (h W (mem_powerset.mpr u)).trans e.ge,?_⟩
  intro W u
  have r := mem_powerset.mpr (u.subset.trans (mem_powerset.mp s))
  rw [e]
  exact (h W r).lt_of_ne fun l => (card_lt_card u).not_ge (k W (mem_filter.mpr ⟨r,l⟩))

structure Omission (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (z : V) (X : Finset (Finset V)) : Prop extends Groups G 5 X where
  cap : ∀ i ∈ cut X, degIn G (insert z (cut X ∪ D)) i ≤ 6
  out : z ∉ cut X
  apart : Disjoint (cut X) D
  ext : z ∉ D
  lim : degIn G (cut X ∪ D) z ≤ 6
  bound : ∀ W ⊆ X, W.Nonempty → expense G D W < 26 * W.card
  ok : ColOn G D 5
  bad : ¬ ColOn G (D ∪ insert z (cut X)) 5

theorem Omission.small [Fintype V] (h : Omission G D z X)
    (few : ∀ Q ∈ X, degIn G Q z ≤ 3)
    (once : ∀ Q ∈ X, ∀ R ∈ X, degIn G Q z = 3 → degIn G R z = 3 → Q = R) :
    5 ≤ degIn G D z := by
  by_contra! l
  obtain ⟨Y,s,m,k⟩ := optimal G D z X
  have u := cut_sub s
  have good : ColOn G (D ∪ insert z (cut Y)) 5 := by
    by_cases p : 0 < profit G D z Y
    · have v := union_subset_union u (Subset.refl D)
      have cap (i) (j : i ∈ cut Y) : degIn G (cut Y ∪ D) i ≤ 6 :=
        (degIn_mono (v.trans (subset_insert z _)) i).trans (h.cap _ (u j))
      have tt := (degIn_mono (G := G) v z).trans h.lim
      have a : Peak G D z Y := ⟨h.toGroups.mono s,fun i j =>
        (degIn_mono subset_union_left i).trans (cap _ j),
        (degIn_mono subset_union_left z).trans tt,fun Q q => few Q (s q),
        fun Q q R r => once Q (s q) R (s r),fun W t => h.bound W (t.trans s),p,k⟩
      exact a.extend cap (h.apart.mono_left u) tt h.ok
    have e : Y = ∅ := by
      by_contra c
      have w := k ∅ (empty_ssubset.mpr (ne_empty_iff_nonempty.mp c))
      have n : profit G D z ∅ = 0 := by simp [profit,expense,e2,links,cut,degIn,anchors]
      exact p (n ▸ w)
    rw [e,union_insert]
    simp [cut]
    apply colOn_of_degIn_lt (v := z)
    · rw [erase_insert h.ext]
      exact h.ok
    rw [← degIn_erase_self,erase_insert h.ext]
    exact l
  have d : Disjoint (cut (X \ Y)) (D ∪ insert z (cut Y)) := by
    rw [disjoint_union_right,disjoint_insert_right]
    exact ⟨h.apart.mono_left (cut_sub sdiff_subset),fun t => h.out (cut_sub sdiff_subset t),
      (h.split s).symm⟩
  have eq : D ∪ insert z (cut Y) ∪ cut (X \ Y) = D ∪ insert z (cut X) := by
    rw [union_assoc,insert_union,← cut_add,union_sdiff_of_subset s]
  obtain ⟨c,r,v⟩ := good
  obtain ⟨f,_,j,e⟩ := restore_fixed (h.toGroups.mono sdiff_subset) (.inr rfl) d
    (fun i b => by
      rw [union_comm,eq,union_insert,union_comm D]
      exact h.cap _ (cut_sub sdiff_subset b)) (paid h.toGroups s h.apart h.ext h.out m) c r v
  rw [eq] at j e
  exact h.bad ⟨f,j,e⟩
end BK9.F.Anchor

end

/-! ## FourTouch -/

section
open Finset
namespace BK9.F.Anchor
open Reverse Reverse.Choice K6Free Quota
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y W U : Finset (Finset V)} {D Q R A B T Z : Finset V} {z i j : V} {c : V → ℕ} {a : ℕ}

theorem Omission.game (h : Omission G D z X) (c : V → ℕ) :
    Game G (banned G D c) 5 X ∧ Quota.Tight G (banned G D c) 5 X := by
  have pay (W) (s : W ⊆ X) (k : W.Nonempty) : expense G D W + 2 ≤ rate 5 * W.card := by
    have := h.bound W s k
    have := card_pos.mpr k
    simp only [rate]
    omega
  refine ⟨BK9.F.game h.toGroups (.inr rfl) h.apart (fun i m =>
    (degIn_mono (subset_insert z _) _).trans (h.cap _ m)) ?_ c,fun W s k =>
      (Nat.add_le_add_right (load_le ..) 2).trans (pay W s.subset k)⟩
  intro W s
  rcases W.eq_empty_or_nonempty with rfl|k
  · simp [expense,e2,cut,links]
  have := pay W s k
  omega

theorem Omission.extent (h : Omission G D z X) (c : V → ℕ) (m : Q ∈ X)
    (k : i ∈ anchors G Q z) : Quota.extra G (banned G D c) X Q i ≤ 1 := by
  obtain ⟨q,e⟩ := mem_anchors.mp k
  have p := h.cap i (cut_mem m q)
  have a : Disjoint ({z} : Finset V) (cut X ∪ D) := by simp [h.out,h.ext]
  rw [← singleton_union,degIn_union a,degIn_union h.apart,cut_drop m,
    degIn_union (h.drop m)] at p
  have o : degIn G {z} i = 1 := by rw [degIn,anchors,card_filter,sum_singleton,ite_eq_left e.symm]
  have := clique_deg (h.cl _ m) q
  have t : (banned G D c i).card ≤ degIn G D i := card_image_le
  unfold Quota.extra
  omega

theorem Omission.choose (h : Omission G D z X) (c : V → ℕ) (m : Q ∈ X)
    (contact : degIn G Q z = 4) :
    ∃ f, Fits G (banned G D c) 5 (cut (X.erase Q)) f ∧ ∀ t : ℕ,
      ∃ i ∈ anchors G Q z, t ∉ locked G (banned G D c) (cut (X.erase Q)) f i := by
  let b := banned G D c
  let S := anchors G Q z
  have eq : S.card = 4 := contact
  have s : S ⊆ Q := filter_subset ..
  obtain ⟨g,w⟩ := h.game c
  by_cases free : ∃ i ∈ S, Quota.extra G b X Q i = 0
  · obtain ⟨i,k,l⟩ := free
    obtain ⟨f,r⟩ := Quota.restore (g.sub (erase_subset Q X))
    refine ⟨f,r,fun t => ⟨i,k,?_⟩⟩
    have x := ext_limit (b := b) (G := G) (X := X) (Q := Q) f i
    rw [l,nonpos_iff_eq_zero,card_eq_zero] at x
    rw [show banned G D c = b from rfl,x]
    simp
  have one (i) (k : i ∈ S) : Quota.extra G b X Q i = 1 :=
    le_antisymm (h.extent c m k) (Nat.one_le_iff_ne_zero.mpr fun x => free ⟨i,k,x⟩)
  have link : ∃ i ∈ S, ∃ j, Sole G b X Q i j := by
    by_contra no
    have p (i) (k : i ∈ S) : 1 ≤ degIn G D i := by
      have n : anchors G (cut (X.erase Q)) i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun j a => no ⟨i,k,j,one i k,mem_anchors.mp a⟩
      have e := one i k
      rw [Quota.extra,degIn,n,card_empty,add_zero] at e
      exact e.ge.trans card_image_le
    have n := h.bound {Q} (singleton_subset_iff.mpr m) (singleton_nonempty _)
    rw [expense,show cut {Q} = Q by simp [cut],five_edges (h.cl _ m),card_singleton] at n
    have r := (sum_le_sum p).trans (sum_le_sum_of_subset s)
    rw [sum_const,smul_eq_mul,mul_one] at r
    unfold links at n
    omega
  obtain ⟨i,k,v,u⟩ := link
  have j := g.used m u.2.1
  obtain ⟨l,y,n⟩ := exists_mem_notMem_of_card_lt_card
    (show (anchors G Q v).card < S.card from j.trans_lt (by omega))
  have ih : Solve V 5 X.card := fun _ _ _ _ _ game => Quota.restore game
  obtain ⟨f,r,x⟩ := g.foil w ih m (s k) (s y) u (one _ y)
    (fun e => n (mem_anchors.mpr ⟨s y,e.symm⟩))
  refine ⟨f,r,fun t => ?_⟩
  by_cases p : t ∈ locked G b (cut (X.erase Q)) f i
  · exact ⟨l,y,x t p⟩
  exact ⟨i,k,p⟩
end BK9.F.Anchor

end

/-! ## Conflate -/

section
open Finset
namespace BK9.F.Anchor
open Reverse Reverse.Choice K6Free Quota
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y W U : Finset (Finset V)} {D Q R A B T Z : Finset V} {z i j : V} {c : V → ℕ} {a : ℕ}

omit [DecidableRel G.Adj] in
theorem merge {b : V → Finset ℕ} (q : G.IsNClique 5 Q) (o : z ∉ Q)
    (small : ∀ i ∈ Q, (b i).card ≤ 2) (low : (b z).card ≤ 2)
    (s : ∀ i ∈ Q, G.Adj z i → (b i).card ≤ 1)
    (free : ∀ t : ℕ, ∃ i ∈ Q, G.Adj z i ∧ t ∉ b i)
    (all : ∀ j ∈ Q, j ≠ i → G.Adj z j) (w : i ∈ Q) (miss : ¬ G.Adj z i) : ∃ f, Fits G b 5 (insert z Q) f := by
  let B (j : V) := if j = i then b i ∪ b z else b j
  let L (j : V) := range 5 \ B j
  have fit : ∃ d, Fits G B 5 Q d := by
    refine hall (L := L) ?_ (fun _ _ => Subset.rfl)
    intro U u
    by_cases eq : U = Q
    · subst U
      rw [q.card_eq,← card_range 5]
      apply card_le_card
      intro t tm
      obtain ⟨v,m,e,n⟩ := free t
      refine mem_biUnion.mpr ⟨v,m,mem_sdiff.mpr ⟨tm,?_⟩⟩
      simpa [B,show v ≠ i from fun y => miss (y ▸ e)] using n
    have lt := (card_lt_card (ssubset_of_subset_of_ne u eq)).trans_eq q.card_eq
    have bound (v) (m : v ∈ U) : 5 ≤ (U.biUnion L).card + (B v).card := by
      have l := card_le_card (subset_biUnion_of_mem L m)
      have r := le_card_sdiff (B v) (range 5)
      rw [card_range] at r
      change 5 - _ ≤ (L v).card at r
      omega
    by_cases k : 1 < U.card
    · obtain ⟨j,m,n⟩ := exists_mem_ne k i
      have r := bound _ m
      simp only [B,n,ite_false] at r
      have := small _ (u m)
      have := s _ (u m) (all j (u m) n)
      omega
    rcases U.eq_empty_or_nonempty with rfl|⟨j,m⟩
    · simp
    have r := bound _ m
    have := small _ (u m)
    by_cases n : j = i
    · subst j
      have := card_union_le (b i) (b z)
      simp only [B,ite_true] at r
      omega
    simp only [B,n,ite_false] at r
    omega
  obtain ⟨d,k⟩ := fit
  have at_i := k.1 i w
  simp only [B,ite_true,mem_union,not_or] at at_i
  have away (j) (m : j ∈ Q) : (if j = z then d i else d j) = d j :=
    by simp [show j ≠ z from fun h => o (h ▸ m)]
  have diff (j) (m : j ∈ Q) (e : G.Adj z j) : d i ≠ d j :=
    k.2 _ w _ m (q.isClique w m (fun t => miss (t ▸ e)))
  refine ⟨fun j => if j = z then d i else d j,?_,?_⟩
  · intro j m
    rcases mem_insert.mp m with rfl|n
    · simp only [ite_true]
      exact ⟨at_i.1,at_i.2.2⟩
    simp only [away _ n]
    by_cases e : j = i
    · subst j
      exact ⟨at_i.1,at_i.2.1⟩
    simpa only [B,e,ite_false] using k.1 j n
  intro v m x n e
  rcases mem_insert.mp m with rfl|p <;> rcases mem_insert.mp n with rfl|r
  · exact (e.ne rfl).elim
  · simp only [away _ r,ite_true]
    exact diff _ r e
  · simp only [away _ p,ite_true]
    exact (diff _ p e.symm).symm
  simp only [away _ p,away _ r]
  exact k.2 _ p _ r e

theorem Omission.noFour (h : Omission G D z X) (m : Q ∈ X) (contact : degIn G Q z = 4) :
    False := by
  obtain ⟨c,l,u⟩ := h.ok
  obtain ⟨f,v,r⟩ := h.choose c m contact
  have g := (h.game c).1
  let b := locked G (banned G D c) (cut (X.erase Q)) f
  have small (i) (j : i ∈ Q) : (b i).card ≤ 2 :=
    (ext_limit f i).trans (g.max m j)
  have low : (b z).card ≤ 2 := by
    have t := h.lim
    rw [degIn_union h.apart,cut_drop m,degIn_union (h.drop m),contact] at t
    have := lock_size (G := G) (b := banned G D c) (A := cut (X.erase Q)) (c := f) z
    have u : (banned G D c z).card ≤ degIn G D z := card_image_le
    unfold b
    omega
  have all (i) (j : i ∈ Q) (e : G.Adj z i) : (b i).card ≤ 1 :=
    (ext_limit f i).trans (h.extent c m (mem_anchors.mpr ⟨j,e⟩))
  have free (t : ℕ) : ∃ i ∈ Q, G.Adj z i ∧ t ∉ b i := by
    obtain ⟨i,j,n⟩ := r t
    exact ⟨_,(mem_anchors.mp j).1,(mem_anchors.mp j).2,n⟩
  have a := card_sdiff_add_card_eq_card (show anchors G Q z ⊆ Q from filter_subset _ _)
  rw [(h.cl _ m).card_eq] at a
  unfold degIn at contact
  obtain ⟨w,eq⟩ := card_eq_one.mp (show (Q \ anchors G Q z).card = 1 by omega)
  obtain ⟨j,n⟩ := mem_sdiff.mp (show w ∈ Q \ anchors G Q z by simp [eq])
  have seen (i) (k : i ∈ Q) (ne : i ≠ w) : G.Adj z i := by
    by_contra no
    have p : i ∈ Q \ anchors G Q z := mem_sdiff.mpr ⟨k,fun t => no (mem_anchors.mp t).2⟩
    exact ne (mem_singleton.mp (eq ▸ p))
  obtain ⟨_,y⟩ := merge (h.cl _ m) (fun k => h.out (cut_mem m k))
    small low all free seen j (fun t => n (mem_anchors.mpr ⟨j,t⟩))
  have join := v.lock y
  rw [union_insert,union_comm,← cut_drop m] at join
  obtain ⟨d,_,k,p⟩ := fit_back ⟨l,u⟩ join
  exact h.bad ⟨d,k,p⟩
end BK9.F.Anchor

end

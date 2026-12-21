import HighSeven.InnerReduction
import HighSeven.Six

namespace Moon
open Finset BK9
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {A Q : Finset V} {k : ℕ}

theorem clique_bound (q : CliqueOn G Q) (c : ColOn G A k) : (A ∩ Q).card ≤ k := by
  obtain ⟨f,a,b⟩ := c
  have sub : (A ∩ Q).image f ⊆ range k := image_subset_iff.mpr
    (fun v hv => mem_range.mpr (a _ (mem_inter.mp hv).1))
  have inj : Set.InjOn f ↑(A ∩ Q) := by
    intro x hx y hy e
    obtain ⟨p,r⟩ := mem_inter.mp hx
    obtain ⟨s,t⟩ := mem_inter.mp hy
    exact by_contra fun ne => b _ p _ s (q _ r _ t ne) e
  simpa only [card_range,card_image_of_injOn inj] using card_le_card sub

end Moon

/-! ## Exchange.C.Match -/

section
namespace V5.C.Match

open BK9 BK9.F BK9.MuleLists BK9.MuleLemmas BK9.Reverse Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U Q : Finset V}

theorem no_dense_nine (m : ChildMinimal G) (n : U.card = 9)
    (d : ∀ v ∈ U, 7 ≤ degIn G U v) : False := by
  classical
  let R := univ \ U
  have out (v) (h : v ∈ U) (g : V → ℕ) : (seen G g R v).card ≤ 2 := by
    have := deg_compl m U v
    have := d v h
    exact (card_seen_le g R v).trans (by unfold R; omega)
  have one (v) (h : v ∈ U) : ((U.erase v) \ anchors G U v).card ≤ 1 := by
    have sub : anchors G U v ⊆ U.erase v := fun w hw =>
      mem_erase.mpr ⟨(mem_anchors.mp hw).2.ne.symm,(mem_anchors.mp hw).1⟩
    rw [card_sdiff_of_subset sub,card_erase_of_mem h,n]
    have := d v h
    unfold degIn at this
    omega
  have step (i : ℕ) (b : i ≤ 3) :
      ∃ T ⊆ U, T.card = 2*i ∧ (∀ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ¬ G.Adj u v) ∧
        ∃ g, Good G g (R ∪ T) ∧ (T.image g).card ≤ i := by
    induction i with
    | zero =>
      have ne : R ≠ univ := by
        obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by omega)
        exact fun h => (mem_sdiff.mp (show u ∈ R by rw [h]; simp)).2 hu
      obtain ⟨g,hg⟩ := m.colOn ne
      exact ⟨∅,empty_subset _,by simp,by simp,g,by simpa using (show Good G g R from hg),by simp⟩
    | succ i ih =>
      obtain ⟨T,sub,t,k,g,hg,a⟩ := ih (by omega)
      have miss : ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ¬ G.Adj x y ∧ x ∉ T := by
        by_contra! h
        exact no_nine m n (T := T) (by omega) h (fun v hv => le_trans (by decide) (d v hv))
      obtain ⟨x,hx,y,hy,xy,non,xt⟩ := miss
      have yt : y ∉ T := by
        intro h
        obtain ⟨z,hz,yz,nz⟩ := k y h
        have e : x = z := card_le_one.mp (one y hy) x
          (mem_sdiff.mpr ⟨mem_erase.mpr ⟨xy,hx⟩,fun r => non (mem_anchors.mp r).2.symm⟩) z
          (mem_sdiff.mpr ⟨mem_erase.mpr ⟨yz.symm,sub hz⟩,fun r => nz (mem_anchors.mp r).2⟩)
        exact xt (e.symm ▸ hz)
      have ban := card_union_le (seen G g R x ∪ seen G g R y) (T.image g)
      have ban' := card_union_le (seen G g R x) (seen G g R y)
      obtain ⟨j,hj,no⟩ := exists_mem_notMem_of_card_lt_card
        (show (seen G g R x ∪ seen G g R y ∪ T.image g).card < (range 8).card by
          rw [card_range]; have := out x hx g; have := out y hy g; omega)
      have free (v : V) (eq : v = x ∨ v = y) : j ∉ seen G g (R ∪ T) v := by
        intro h
        obtain ⟨w,hw,e,rfl⟩ := mem_seen.mp h
        apply no
        rcases mem_union.mp hw with r|r
        · have u : g w ∈ seen G g R v := mem_seen.mpr ⟨w,r,e,rfl⟩
          rcases eq with rfl|rfl <;> simp [u]
        exact mem_union_right _ (mem_image_of_mem g r)
      obtain ⟨g',old,good,gx,gy⟩ := colour_pair hg
        (show x ∉ R ∪ T by simp [R,hx,xt]) (show y ∉ R ∪ T by simp [R,hy,yt]) xy non
        (mem_range.mp hj) (free x (.inl rfl)) (free y (.inr rfl))
      rw [union_assoc] at good
      refine ⟨T ∪ {x,y},union_subset sub (insert_subset hx (singleton_subset_iff.mpr hy)),?_,?_,
        g',good,?_⟩
      · rw [card_union_of_disjoint (by simp [xt,yt]),card_pair xy,t]; omega
      · intro v hv
        rcases mem_union.mp hv with m|m
        · obtain ⟨z,hz,e,l⟩ := k _ m
          exact ⟨z,mem_union_left _ hz,e,l⟩
        rcases mem_insert.mp m with rfl|h
        · exact ⟨y,by simp,xy,non⟩
        rw [mem_singleton.mp h]
        exact ⟨x,by simp,xy.symm,fun e => non e.symm⟩
      · have e : T.image g' = T.image g := image_congr fun v hv => old v (mem_union_right _ hv)
        rw [image_union,e]
        simp only [image_insert,image_singleton,gx,gy,insert_eq_of_mem (mem_singleton_self j)]
        exact (card_union_le ..).trans (by rw [card_singleton]; omega)
  obtain ⟨T,t,h,_,g,good,few⟩ := step 3 le_rfl
  let D := U \ T
  have three : D.card = 3 := by unfold D; rw [card_sdiff_of_subset t,n,h]
  have eq : univ \ D = R ∪ T := by ext; simp [R,D]; tauto
  let L (v : D) := range 8 \ seen G g (univ \ D) v.val
  have size (v : D) : 3 ≤ (L v).card := by
    have sub : seen G g (univ \ D) v.val ⊆ seen G g R v.val ∪ T.image g := by
      rw [eq]
      intro i hi
      obtain ⟨w,hw,e,rfl⟩ := mem_seen.mp hi
      rcases mem_union.mp hw with r|r
      · exact mem_union_left _ (mem_seen.mpr ⟨w,r,e,rfl⟩)
      exact mem_union_right _ (mem_image_of_mem g r)
    have a := (card_le_card sub).trans (card_union_le ..)
    have := out _ (mem_sdiff.mp v.property).1 g
    have z := le_card_sdiff (seen G g (univ \ D) v.val) (range 8)
    rw [card_range] at z
    unfold L
    omega
  have hall (S : Finset D) : S.card ≤ (S.biUnion L).card := by
    rcases S.eq_empty_or_nonempty with rfl|⟨v,hv⟩
    · simp
    have a := card_le_univ S
    rw [Fintype.card_coe,three] at a
    exact a.trans ((size v).trans (card_le_card (subset_biUnion_of_mem L hv)))
  obtain ⟨c,inj,leg⟩ := (all_card_le_biUnion_card_iff_exists_injective L).mp hall
  rw [← eq] at good
  exact m.not_colorable ((colOn_univ_iff G 8).mp (fill good inj leg))

theorem extend_matching (m : ChildMinimal G) (proper : Q ≠ univ)
    {J : V → V → Prop} (sym : ∀ x y, J x y → J y x) (ir : ∀ x, ¬ J x x)
    (mat : ∀ x y z, J x y → J x z → y = z)
    (spare : ∀ x ∈ Q, ∀ y ∈ Q, J x y → degIn G Q x ≤ 8) :
    ∃ g, Good G g Q ∧ ∀ x ∈ Q, ∀ y ∈ Q, J x y → g x ≠ g y := by
  classical
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∨ J x y
    symm := ⟨fun x y e => e.imp (fun a => a.symm) (sym x y)⟩
    loopless := ⟨fun x e => e.elim (G.loopless.irrefl x) (ir x)⟩ }
  have plus (S : Finset V) (x : V) : degIn H S x ≤ degIn G S x + 1 := by
    have sub : anchors H S x ⊆ anchors G S x ∪ S.filter (J x) := by
      intro y hy
      obtain ⟨m,e⟩ := mem_anchors.mp hy
      rcases e with a|a
      · exact mem_union_left _ (mem_anchors.mpr ⟨m,a⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨m,a⟩)
    have l : (S.filter (J x)).card ≤ 1 := card_le_one.mpr fun y hy z hz =>
      mat _ y z (mem_filter.mp hy).2 (mem_filter.mp hz).2
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left l _))
  have col : ColOn H Q 8 := by
    apply m.colOn_of_le H (fun _ _ h => Or.inl h) proper
    · intro x hx
      by_cases j : ∃ y ∈ Q, J x y
      · obtain ⟨y,hy,e⟩ := j
        exact (plus Q x).trans (Nat.add_le_add_right (spare x hx y hy e) 1)
      have sub : anchors H Q x ⊆ anchors G Q x := by
        intro y hy
        obtain ⟨m,e⟩ := mem_anchors.mp hy
        exact mem_anchors.mpr ⟨m,Or.resolve_right e (fun a => j ⟨y,m,a⟩)⟩
      exact (card_le_card sub).trans ((degIn_le_degree Q x).trans (m.degree_le x))
    intro K _ h
    apply no_dense_nine m h.card_eq
    intro x hx
    have a := le_degIn_of_subset (G := H) (v := x) (erase_subset x K)
      (fun u hu => h.isClique hx (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm)
    rw [card_erase_of_mem hx,h.card_eq] at a
    have := plus K x
    omega
  obtain ⟨g,b,k⟩ := col
  exact ⟨g,⟨b,fun x hx y hy e => k x hx y hy (.inl e)⟩,fun x hx y hy e => k x hx y hy (.inr e)⟩

theorem rainbow_eight (m : Minimum G) (q : G.IsNClique 8 Q) :
    ∃ g, Good G g (univ \ Q) ∧ ∀ i ∈ Q,
      Set.InjOn g (anchors G (univ \ Q) i : Set V) := by
  let R := univ \ Q
  let J := fun x y => x ≠ y ∧ x ∈ R ∧ y ∈ R ∧ ∃ i ∈ Q, G.Adj i x ∧ G.Adj i y
  have sym : ∀ x y, J x y → J y x := by
    rintro x y ⟨n,h,k,i,hi,a,b⟩
    exact ⟨n.symm,k,h,i,hi,b,a⟩
  have mat : ∀ x y z, J x y → J x z → y = z := by
    rintro x y z ⟨xy,hx,hy,i,hi,ix,iy⟩ ⟨xz,_,hz,j,hj,jx,jz⟩
    have e : i = j := card_le_one.mp
      (m.childMinimal.degIn_eight_le_one Q q x (mem_sdiff.mp hx).2)
      i (mem_anchors.mpr ⟨hi,ix.symm⟩) j (mem_anchors.mpr ⟨hj,jx.symm⟩)
    subst j
    have l := outer q hi
    have := m.degree_le i
    have xh : x ∈ anchors G R i := mem_anchors.mpr ⟨hx,ix⟩
    have u : ((anchors G R i).erase x).card ≤ 1 := by
      rw [card_erase_of_mem xh]
      unfold R at *
      unfold degIn at l
      omega
    exact card_le_one.mp u y (mem_erase.mpr ⟨xy.symm,mem_anchors.mpr ⟨hy,iy⟩⟩)
      z (mem_erase.mpr ⟨xz.symm,mem_anchors.mpr ⟨hz,jz⟩⟩)
  have proper : R ≠ univ := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Q.card by rw [q.card_eq]; decide)
    exact fun h => (mem_sdiff.mp (show x ∈ R by rw [h]; simp)).2 hx
  have spare : ∀ x ∈ R, ∀ y ∈ R, J x y → degIn G R x ≤ 8 := by
    rintro x _ y _ ⟨_,_,_,i,hi,ix,_⟩
    have a := (degIn_pos_iff (G := G) (v := x) (J := Q)).mpr ⟨i,hi,ix.symm⟩
    have b := deg_compl m.childMinimal Q x
    unfold R
    omega
  obtain ⟨g,hg,k⟩ := extend_matching m.childMinimal proper sym (fun _ e => e.1 rfl) mat spare
  refine ⟨g,hg,?_⟩
  intro i hi x hx y hy eq
  obtain ⟨a,b⟩ := mem_anchors.mp hx
  obtain ⟨c,d⟩ := mem_anchors.mp hy
  exact by_contra fun ne => k x a y c ⟨ne,a,c,i,hi,b,d⟩ eq

end V5.C.Match

end

/-! ## Exchange.A.Pins -/

section
namespace V5.A.Pins
open Finset BK9 BK9.Reverse BK9.F BK9.MuleLists V5.Questions

variable {V : Type} [Fintype V] [DecidableEq V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {Q L F T : Finset V} {x y : V}

def close (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (x y : V) :=
  ∃ K ⊆ anchors G L x ∩ anchors G L y, G.IsNClique 4 K

omit [Fintype V] in
theorem far (ts : T ⊆ L) (n : 4 ≤ T.card)
    (low : ∀ v ∈ T, degIn G L v ≤ 5) (cap : ∀ v ∈ L, degIn G L v ≤ 6)
    (ind : ∀ v ∈ T, ∀ w ∈ T, ¬ G.Adj v w) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ close G L x y := by
  classical
  by_contra! bad
  obtain ⟨S,st,sz⟩ := exists_subset_card_eq n
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1 < S.card by omega) x
  let N := anchors G L x
  have lim : N.card ≤ 5 := low x (st hx)
  have small (v) (hv : v ∈ S.erase x) : (N \ anchors G L v).card ≤ 1 := by
    obtain ⟨d,h⟩ := mem_erase.mp hv
    obtain ⟨K,s,k⟩ := bad x (st hx) v (st h) d.symm
    have t := card_le_card s
    rw [k.card_eq] at t
    have := card_sdiff_add_card_inter N (anchors G L v)
    change 4 ≤ (N ∩ anchors G L v).card at t
    omega
  obtain ⟨K,s,k⟩ := bad x (st hx) y (st hy) ne.symm
  let D := (S.erase x).biUnion fun v => N \ anchors G L v
  have bd : D.card ≤ 3 := by
    refine card_biUnion_le.trans ((sum_le_sum small).trans ?_)
    simp [card_erase_of_mem hx,sz]
  obtain ⟨u,uk,ud⟩ := exists_mem_notMem_of_card_lt_card
    (show D.card < K.card by rw [k.card_eq]; omega)
  have un := (mem_inter.mp (s uk)).1
  have adj (v) (hv : v ∈ S) : G.Adj u v := by
    by_cases e : v = x
    · subst v
      exact (mem_anchors.mp un).2.symm
    have m : u ∈ anchors G L v := by
      by_contra h
      exact ud (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨e,hv⟩,mem_sdiff.mpr ⟨un,h⟩⟩)
    exact (mem_anchors.mp m).2.symm
  have sub : S ∪ K.erase u ⊆ anchors G L u := by
    refine union_subset (fun v hv => mem_anchors.mpr ⟨ts (st hv),adj v hv⟩) ?_
    intro v hv
    obtain ⟨nu,h⟩ := mem_erase.mp hv
    exact mem_anchors.mpr ⟨(mem_anchors.mp (mem_inter.mp (s h)).1).1,k.isClique uk h nu.symm⟩
  have d : Disjoint S (K.erase u) := disjoint_left.mpr fun v h j =>
    ind x (st hx) v (st h) (mem_anchors.mp (mem_inter.mp (s (mem_erase.mp j).2)).1).2
  have t := (card_le_card sub).trans (cap u (mem_anchors.mp un).1)
  rw [card_union_of_disjoint d,sz,card_erase_of_mem uk,k.card_eq] at t
  contradiction

omit [Fintype V] in
theorem project (col : ColOn G L 5) (xl : x ∈ L) (yl : y ∈ L)
    (ne : x ≠ y) (nc : ¬ close G L x y)
    (eq : ∀ c : V → ℕ, (∀ i ∈ L, c i < 5) →
      (∀ v ∈ L, ∀ w ∈ L, G.Adj v w → c v ≠ c w) → c x = c y)
    (cap : ∀ v ∈ L, degIn G L v ≤ 6)
    (bx : degIn G L x ≤ 5) (by' : degIn G L y ≤ 5)
    (edge : ∀ a b, J.Adj a b ↔ G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) :
    Projected J L := by
  obtain ⟨c,b,g⟩ := col
  have sub (a) (ha : a ≠ x) (hb : a ≠ y) (v) (e : J.Adj a v) : G.Adj a v :=
    ((edge _ _).mp e).resolve_right (by simp [ha,hb])
  refine ⟨?_,⟨x,BK9.K6Free.mem_removable.mpr ⟨xl,?_,?_,?_⟩⟩,?_,?_⟩
  · rintro ⟨f,bf,gf⟩
    exact gf x xl y yl ((edge _ _).mpr (by simp)) (eq f bf fun v hv w hw e =>
      gf v hv w hw ((edge _ _).mpr (.inl e)))
  · exact c
  · exact fun v h => b v (mem_erase.mp h).2
  · intro v hv w hw e
    exact g v (mem_erase.mp hv).2 w (mem_erase.mp hw).2
      (((edge _ _).mp e).resolve_right (by have := (mem_erase.mp hv).1; have := (mem_erase.mp hw).1; grind))
  · intro v hv
    have vl := (BK9.K6Free.mem_removable.mp hv).1
    by_cases vx : v = x
    · subst v
      have a : anchors J L x ⊆ insert y (anchors G L x) := by
        intro z h
        obtain ⟨l,e⟩ := mem_anchors.mp h
        have := (edge _ _).mp e
        simp only [mem_insert,mem_anchors]
        grind
      exact (card_le_card a).trans ((card_insert_le ..).trans (Nat.add_le_add_right bx 1))
    by_cases vy : v = y
    · subst v
      have a : anchors J L y ⊆ insert x (anchors G L y) := by
        intro z h
        obtain ⟨l,e⟩ := mem_anchors.mp h
        have := (edge _ _).mp e
        simp only [mem_insert,mem_anchors]
        grind
      exact (card_le_card a).trans ((card_insert_le ..).trans (Nat.add_le_add_right by' 1))
    exact (card_le_card (show anchors J L v ⊆ anchors G L v from fun z hz =>
      mem_anchors.mpr ⟨(mem_anchors.mp hz).1,sub v vx vy z (mem_anchors.mp hz).2⟩)).trans (cap v vl)
  intro K s k
  have both : x ∈ K ∧ y ∈ K := by
    by_contra h
    have cl : CliqueOn G K := by
      intro a ha d hd ad
      exact ((edge _ _).mp (k.isClique ha hd ad)).resolve_right (by grind)
    have p := Moon.clique_bound cl (show ColOn G L 5 from ⟨c,b,g⟩)
    rw [inter_eq_right.mpr s,k.card_eq] at p
    contradiction
  apply nc
  have le : {x,y} ⊆ K := insert_subset both.1 (singleton_subset_iff.mpr both.2)
  have help (v) (hv : v ∈ K \ {x,y}) (w) (hw : w ∈ K) (d : v ≠ w) :
      G.Adj v w := by
    obtain ⟨i,j⟩ := mem_sdiff.mp hv
    simp at j
    exact sub v j.1 j.2 w (k.isClique i hw d)
  refine ⟨K \ {x,y},?_,⟨fun a ha v hv => help a ha v (mem_sdiff.mp hv).1,?_⟩⟩
  · intro a ha
    obtain ⟨i,j⟩ := mem_sdiff.mp ha
    simp at j
    exact mem_inter.mpr ⟨mem_anchors.mpr ⟨s i,(help _ ha _ both.1 j.1).symm⟩,
      mem_anchors.mpr ⟨s i,(help _ ha _ both.2 j.2).symm⟩⟩
  rw [card_sdiff_of_subset le,card_pair ne,k.card_eq]
theorem pin (m : Minimum G) {c : V → ℕ} (hc : Good G c (univ \ Q))
    (ts : T ⊆ univ \ Q) (n : 4 ≤ T.card)
    (hit : ∀ v ∈ T, ∃ u ∈ Q, G.Adj u v)
    (hi : ∀ v ∈ T, 3 ≤ c v)
    (lock : ∀ d : V → ℕ, Good G d (univ \ Q) →
      (∀ v ∈ univ \ Q, c v < 3 → d v = c v) →
      ∀ u : V, (∀ v ∈ T, v ≠ u → 3 ≤ d v) →
      ∀ v ∈ T, ∀ w ∈ T, d v = d w) : ForcedPair G Q := by
  classical
  let R := univ \ Q
  let P (d : V → ℕ) := Good G d R ∧ (∀ v ∈ R, c v < 3 → d v = c v) ∧ ∀ v ∈ T, 3 ≤ d v
  let side (d : V → ℕ) := R.filter fun v => d v < 3
  let U := R.powerset.filter fun F => ∃ d, P d ∧ side d = F
  have init : side c ∈ U := mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),c,
    ⟨hc,fun _ _ _ => rfl,hi⟩,rfl⟩
  obtain ⟨F,hF,hmax⟩ := exists_max_image U card ⟨_,init⟩
  obtain ⟨d,⟨gd,fix,dt⟩,rfl⟩ := (mem_filter.mp hF).2
  let F := side d
  let L := R \ F
  have fs : F ⊆ R := filter_subset ..
  have ls : L ⊆ R := sdiff_subset
  have fl : F ∪ L = R := union_sdiff_of_subset fs
  have tl : T ⊆ L := fun v hv => mem_sdiff.mpr ⟨ts hv,fun k =>
    (dt v hv).not_gt (mem_filter.mp k).2⟩
  have f3 : ColOn G F 3 := ⟨d,fun _ h => (mem_filter.mp h).2,
    fun u h v k => gd.2 u (fs h) v (fs k)⟩
  have up (v) (h : v ∈ L) : 3 ≤ d v :=
    le_of_not_gt fun k => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨ls h,k⟩)
  have l5 : ColOn G L 5 := by
    refine ⟨fun v => d v - 3,fun v h => ?_,fun v h w k e => ?_⟩
    · change d v - 3 < 5
      have := gd.1 v (ls h)
      omega
    change d v - 3 ≠ d w - 3
    have := gd.2 v (ls h) w (ls k) e
    have := up v h
    have := up w k
    omega
  have dom (x) (xl : x ∈ L) : 3 ≤ degIn G F x := by
    by_contra! lt
    obtain ⟨i,im,miss⟩ := exists_mem_notMem_of_card_lt_card
      (show (seen G d F x).card < (range 3).card by
        rw [card_range]; exact (card_seen_le ..).trans_lt lt)
    have il := mem_range.mp im
    let f := Function.update d x i
    have fx : f x = i := Function.update_self ..
    have fo (v) (ne : v ≠ x) : f v = d v := Function.update_of_ne ne ..
    have xr := ls xl
    have gr : Good G f R := by
      have no : i ∉ seen G d (R.erase x) x := by
        intro a
        obtain ⟨v,h,e,eq⟩ := mem_seen.mp a
        exact miss (mem_seen.mpr ⟨v,mem_filter.mpr ⟨(mem_erase.mp h).2,eq ▸ il⟩,e,eq⟩)
      have h := extend_one (gd.mono (erase_subset x R)) (notMem_erase x R) (by omega : i < 8) no
      rwa [insert_erase xr] at h
    have fixed (v) (h : v ∈ R) (a : c v < 3) : f v = c v := by
      have ne : v ≠ x := by
        rintro rfl
        exact (up _ xl).not_gt ((fix _ h a).symm ▸ a)
      exact (fo v ne).trans (fix v h a)
    have rest (v) (h : v ∈ T) (k : v ≠ x) : 3 ≤ f v := by rw [fo _ k]; exact dt v h
    have all (v) (h : v ∈ T) : 3 ≤ f v := by
      obtain ⟨w,hw,ne⟩ := exists_mem_ne (show 1 < T.card by omega) x
      rw [lock f gr fixed x rest v h w hw]
      exact rest w hw ne
    have sub : insert x F ⊆ side f := by
      refine insert_subset (mem_filter.mpr ⟨xr,by rw [fx]; exact il⟩) ?_
      intro v h
      have ne : v ≠ x := by rintro rfl; exact (mem_sdiff.mp xl).2 h
      exact mem_filter.mpr ⟨fs h,by rw [fo _ ne]; exact (mem_filter.mp h).2⟩
    have z := (card_le_card sub).trans (hmax _ (mem_filter.mpr
      ⟨mem_powerset.mpr (filter_subset ..),f,⟨gr,fixed,all⟩,rfl⟩))
    rw [card_insert_of_notMem (mem_sdiff.mp xl).2] at z
    exact Nat.not_succ_le_self _ z
  have bound (v) (vl : v ∈ L) : degIn G L v + degIn G Q v ≤ 6 := by
    have e := degIn_union (G := G) (show Disjoint F L from disjoint_sdiff) v
    rw [fl] at e
    have := dom v vl
    have z := MuleLemmas.deg_compl m.childMinimal Q v
    change degIn G R v + degIn G Q v ≤ 9 at z
    omega
  have cap (v) (vl : v ∈ L) : degIn G L v ≤ 6 := by have := bound v vl; omega
  have low (v) (vt : v ∈ T) : degIn G L v ≤ 5 := by
    obtain ⟨u,hu,e⟩ := hit v vt
    have : 0 < degIn G Q v := degIn_pos_iff.mpr ⟨u,hu,e.symm⟩
    have := bound v (tl vt)
    omega
  have ind (x) (xt : x ∈ T) (y) (yt : y ∈ T) (e : G.Adj x y) : False :=
    gd.2 x (ts xt) y (ts yt) e (lock d gd fix x (fun v h _ => dt v h) x xt y yt)
  obtain ⟨x,xt,y,yt,ne,nc⟩ := far tl n low cap ind
  let J : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    symm := ⟨by intro a b h; rcases h with h|h|h; exact .inl h.symm; all_goals grind⟩
    loopless := ⟨by intro a h; rcases h with h|h|h; exact h.ne rfl; all_goals grind⟩ }
  refine ⟨F,L,fl,disjoint_sdiff,f3,l5,x,tl xt,y,tl yt,ne,ind x xt y yt,
    hit x xt,hit y yt,J,inferInstance,fun _ _ => Iff.rfl,
    project l5 (tl xt) (tl yt) ne nc ?_ cap (low _ xt) (low _ yt) (fun _ _ => Iff.rfl)⟩
  intro a ba ga
  let f := fun v => if v ∈ F then d v else 3 + a v
  have right (v) (h : v ∈ L) : f v = 3 + a v := ite_eq_right (mem_sdiff.mp h).2
  have good : Good G f R := by
    have lr (v) (h : v ∈ R) (k : v ∉ F) : v ∈ L := mem_sdiff.mpr ⟨h,k⟩
    have sm (v) (h : v ∈ F) : d v < 3 := (mem_filter.mp h).2
    constructor
    · intro v h
      by_cases k : v ∈ F
      · simpa [f,k] using gd.1 v h
      rw [right _ (lr _ h k)]
      have := ba v (lr _ h k)
      omega
    intro u hu v hv e
    by_cases i : u ∈ F <;> by_cases j : v ∈ F <;> simp only [f,i,j,ite_true,ite_false]
    · exact gd.2 u hu v hv e
    · have := sm u i; omega
    · have := sm v j; omega
    have := ga u (lr _ hu i) v (lr _ hv j) e
    omega
  have fixed (v) (h : v ∈ R) (a : c v < 3) : f v = c v := by
    have e := fix v h a
    have i : v ∈ F := mem_filter.mpr ⟨h,e.symm ▸ a⟩
    simpa [f,i] using e
  have eq := lock f good fixed x (fun v h _ => by rw [right _ (tl h)]; omega) x xt y yt
  rw [right _ (tl xt),right _ (tl yt)] at eq
  omega

theorem obstruction (m : Minimum G) {c : V → ℕ} (hc : Good G c (univ \ Q))
    {n : ℕ} (q : G.IsNClique n Q) :
    ∃ S ⊆ Q, ∃ B : Finset ℕ, n ≤ S.card + 1 ∧ 9 ≤ S.card + B.card ∧
      ∀ i ∈ S, B ⊆ seen G c (univ \ Q) i := by
  let L (i : Q) := range 8 \ seen G c (univ \ Q) i.val
  have fail : ¬ ∀ S : Finset Q, S.card ≤ (S.biUnion L).card := by
    intro f
    obtain ⟨g,inj,legal⟩ := (all_card_le_biUnion_card_iff_exists_injective L).mp f
    exact m.crit.1 (fill hc inj legal)
  push Not at fail
  obtain ⟨S,hs⟩ := fail
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
  have l := card_le_card (subset_biUnion_of_mem L hv)
  have d := outer q v.property
  have := m.degree_le v.val
  have := card_seen_le (G := G) c (univ \ Q) v.val
  have b := le_card_sdiff (seen G c (univ \ Q) v.val) (range 8)
  rw [card_range] at b
  change (range 8 \ seen G c (univ \ Q) v.val).card ≤ (S.biUnion L).card at l
  have k := le_card_sdiff (S.biUnion L) (range 8)
  rw [card_range] at k
  have eq := card_image_of_injective S (@Subtype.val_injective V (· ∈ Q))
  refine ⟨S.image Subtype.val, image_subset_iff.mpr (fun i _ => i.property),
    range 8 \ S.biUnion L, by omega,by omega,?_⟩
  intro i hi a ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  exact by_contra fun h => (mem_sdiff.mp ha).2 (mem_biUnion.mpr
    ⟨v,hv,mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,h⟩⟩)

theorem rows (m : Minimum G) {n : ℕ} (q : G.IsNClique n Q)
    {c : V → ℕ} (hc : Good G c (univ \ Q))
    (sz : 4 ≤ T.card) (r : V → V)
    (atQ : ∀ t ∈ T, r t ∈ Q)
    (term : ∀ t ∈ T, t ∈ anchors G (univ \ Q) (r t))
    (hi : ∀ t ∈ T, 3 ≤ c t)
    (single : ∀ t ∈ T, ∀ v ∈ anchors G (univ \ Q) (r t), v ≠ t → c v < 3)
    (diff : ∀ x : V, ∀ B : Finset ℕ, B ⊆ range 3 →
      (∀ t ∈ T, t ≠ x → B ⊆ seen G c (univ \ Q) (r t)) → n + B.card ≤ 8) :
    ForcedPair G Q := by
  have adj (v) (h : v ∈ T) := mem_anchors.mp (term v h)
  apply pin m hc (fun v h => (adj v h).1) sz (fun v h => ⟨_,atQ v h,(adj v h).2⟩) hi
  intro d gd fix u high
  obtain ⟨S,sub,B,ns,large,all⟩ := obstruction m gd q
  have inj {v w} (a : v ∈ T) (b : w ∈ T) (e : r v = r w) : v = w := by
    by_contra ne
    exact (hi w b).not_gt (single v a w (e.symm ▸ term w b) (Ne.symm ne))
  have incl (v) (vt : v ∈ T) (vs : r v ∈ S) (b) (hb : b ∈ B) :
      b = d v ∨ b ∈ seen G c (univ \ Q) (r v) ∩ range 3 := by
    obtain ⟨z,zr,e,rfl⟩ := mem_seen.mp (all _ vs hb)
    by_cases eq : z = v
    · exact .inl (by rw [eq])
    have small := single v vt z (mem_anchors.mpr ⟨zr,e⟩) eq
    rw [fix z zr small]
    exact .inr (mem_inter.mpr ⟨mem_seen.mpr ⟨z,zr,e,rfl⟩,mem_range.mpr small⟩)
  have card := card_le_card sub
  rw [q.card_eq] at card
  have highB (w) (wt : w ∈ T) (ws : r w ∈ S) (big : 3 ≤ d w)
      (v) (vt : v ∈ T) (vs : r v ∈ S) :
      (B ∩ range 3) ⊆ seen G c (univ \ Q) (r v) := by
    intro b hb
    obtain ⟨a,k⟩ := mem_inter.mp hb
    have lo := mem_range.mp k
    rcases incl v vt vs b a with e|h
    · by_cases vw : v = w
      · subst v; omega
      have k : d v < 3 := by omega
      have nu : v = u := by_contra fun n => (high v vt n).not_gt k
      have sm : B ⊆ range 3 := by
        intro j hj
        exact (incl v vt vs j hj).elim (fun z => mem_range.mpr (by omega)) (fun z => (mem_inter.mp z).2)
      have lt : B.card + n ≤ 9 := by
        have l : B ⊆ seen G c (univ \ Q) (r w) := by
          intro j hj
          have := mem_range.mp (sm hj)
          exact (mem_inter.mp ((incl w wt ws j hj).resolve_left (by omega))).1
        have cr := outer q (atQ w wt)
        have := m.degree_le (r w)
        have f := card_seen_le (G := G) c (univ \ Q) (r w)
        have add := card_le_card (insert_subset (mem_seen.mpr ⟨w,(adj w wt).1,(adj w wt).2,rfl⟩) l)
        rw [card_insert_of_notMem (fun k => (hi w wt).not_gt (mem_range.mp (sm k)))] at add
        omega
      have eqS : S = Q := eq_of_subset_of_card_le sub (by rw [q.card_eq]; omega)
      have z := diff u B sm (by
        intro t ht nt j hj
        have := mem_range.mp (sm hj)
        have := high t ht nt
        exact (mem_inter.mp ((incl t ht (eqS.symm ▸ atQ t ht) j hj).resolve_left (by omega))).1)
      omega
    exact (mem_inter.mp h).1
  have full : ∀ v ∈ T, r v ∈ S := by
    intro a ha
    by_contra na
    have ss := card_le_card (insert_subset (atQ a ha) sub)
    rw [card_insert_of_notMem na,q.card_eq] at ss
    have union : insert (r a) S = Q := eq_of_subset_of_card_le (insert_subset (atQ a ha) sub)
      (by rw [card_insert_of_notMem na,q.card_eq]; omega)
    have rest (v) (hv : v ∈ T) (ne : v ≠ a) : r v ∈ S :=
      (mem_insert.mp (show r v ∈ insert (r a) S from union.symm ▸ atQ v hv)).resolve_left
        (fun e => ne (inj hv ha e))
    obtain ⟨w,hw,ne⟩ := exists_mem_ne (show 1 < (T.erase a).card by
      rw [card_erase_of_mem ha]; omega) u
    obtain ⟨wa,wt⟩ := mem_erase.mp hw
    have ws := rest w wt wa
    have b := diff a (B ∩ range 3) inter_subset_right
      (fun v vt nv => highB w wt ws (high w wt ne) v vt (rest v vt nv))
    have inc : B ⊆ insert (d w) (B ∩ range 3) := fun j hj => mem_insert.mpr
      ((incl w wt ws j hj).imp_right fun h => mem_inter.mpr ⟨hj,(mem_inter.mp h).2⟩)
    have := (card_le_card inc).trans (card_insert_le ..)
    omega
  obtain ⟨w,wt,ne⟩ := exists_mem_ne (show 1 < T.card by omega) u
  have b := diff u (B ∩ range 3) inter_subset_right
    (fun v vt _ => highB w wt (full w wt) (high w wt ne) v vt (full v vt))
  obtain ⟨j,hj,jn⟩ := exists_mem_notMem_of_card_lt_card
    (show (B ∩ range 3).card < B.card by omega)
  have same (v) (vt : v ∈ T) :=
    (incl v vt (full v vt) j hj).resolve_right (fun k => jn (mem_inter.mpr ⟨hj,(mem_inter.mp k).2⟩))
  exact fun v vt z zt => (same v vt).symm.trans (same z zt)

end V5.A.Pins

end

/-! ## Exchange.C.Spectrum -/

section
namespace V5.C.Spectrum

open BK9 BK9.F BK9.MuleLists BK9.MuleLemmas BK9.Reverse Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q S : Finset V} {g : V → ℕ} {a b c : ℕ}

def hits (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (g : V → ℕ) (a : ℕ) :=
  Q.filter fun i => a ∈ seen G g (univ \ Q) i

def Active (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (g : V → ℕ) :=
  ∃ S ⊆ Q, 7 ≤ S.card ∧ ∀ i ∈ S, Set.InjOn g (anchors G (univ \ Q) i : Set V)

def Double (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (g : V → ℕ) :=
  ∃ a b, a ≠ b ∧ hits G Q g a = Q ∧ hits G Q g b = Q

structure Focus (G : SimpleGraph V) [DecidableRel G.Adj] (Q S : Finset V)
    (g : V → ℕ) (b : ℕ) : Prop where
  good : Good G g (univ \ Q)
  many : 7 ≤ S.card
  sub : S ⊆ hits G Q g b
  inj : ∀ i ∈ S, Set.InjOn g (anchors G (univ \ Q) i : Set V)
  law : (∀ a, a ≠ b → 7 ≤ (hits G Q g a).card →
    S ⊆ hits G Q g a ∧ (hits G Q g a).card = 7) ∨
    (S = Q ∧ Double G Q g ∧ ∀ f, Good G f (univ \ Q) → Active G Q f → Double G Q f)

theorem hit_sub : hits G Q g a ⊆ Q := filter_subset _ _

theorem width (m : Minimum G) (q : G.IsNClique 8 Q) {i : V} (hi : i ∈ Q) :
    (seen G g (univ \ Q) i).card ≤ 2 := by
  have := outer q hi
  have := m.degree_le i
  exact (card_seen_le ..).trans (by omega)

theorem common (m : Minimum G) (q : G.IsNClique 8 Q) (h : Good G g (univ \ Q)) :
    (∃ b, hits G Q g b = Q) ∨
    ∃ b a, b ≠ a ∧ 7 ≤ (hits G Q g b ∩ hits G Q g a).card := by
  obtain ⟨D,s,B,n,k,all⟩ := A.Pins.obstruction m h q
  have l := card_le_card s
  rw [q.card_eq] at l
  have db (a) (ha : a ∈ B) : D ⊆ hits G Q g a :=
    fun i hi => mem_filter.mpr ⟨s hi,all _ hi ha⟩
  by_cases e : D.card = 8
  · obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
    have := card_le_card (db b hb)
    exact .inl ⟨b,eq_of_subset_of_card_le hit_sub (by rw [q.card_eq]; omega)⟩
  obtain ⟨b,a,hb,ha,ba⟩ := one_lt_card_iff.mp (show 1 < B.card by omega)
  exact .inr ⟨b,a,ba,le_trans (by omega : 7 ≤ D.card)
    (card_le_card (subset_inter (db b hb) (db a ha)))⟩

theorem unique (m : Minimum G) (q : G.IsNClique 8 Q)
    (hb : 7 ≤ (hits G Q g b).card)
    (ha : 6 ≤ (hits G Q g a).card) (hc : 6 ≤ (hits G Q g c).card)
    (ab : a ≠ b) (cb : c ≠ b) : a = c := by
  by_contra ac
  have n (A B : Finset V) (u : A ⊆ Q) (v : B ⊆ Q) : A.card + B.card ≤ 8 + (A ∩ B).card := by
    have := card_le_card (union_subset u v)
    rw [q.card_eq] at this
    have := card_union_add_card_inter A B
    omega
  have u := n (hits G Q g b) (hits G Q g a) (hit_sub (G := G) (g := g) (a := b)) (hit_sub (G := G) (g := g) (a := a))
  have v := n (hits G Q g b ∩ hits G Q g a) (hits G Q g c) (show hits G Q g b ∩ hits G Q g a ⊆ Q from inter_subset_left.trans hit_sub) (hit_sub (G := G) (g := g) (a := c))
  obtain ⟨i,hi⟩ := card_pos.mp
    (show 0 < (hits G Q g b ∩ hits G Q g a ∩ hits G Q g c).card by omega)
  obtain ⟨l,r⟩ := mem_inter.mp hi
  obtain ⟨z,t⟩ := mem_inter.mp l
  have sub : {a,b,c} ⊆ seen G g (univ \ Q) i :=
    insert_subset (mem_filter.mp t).2 (insert_subset (mem_filter.mp z).2
      (singleton_subset_iff.mpr (mem_filter.mp r).2))
  have k := (card_le_card sub).trans (width m q (hit_sub r))
  rw [card_insert_of_notMem (by simp [ab,ac]),card_pair cb.symm] at k
  contradiction

theorem injective (m : Minimum G) (q : G.IsNClique 8 Q)
    {i : V} (ia : i ∈ hits G Q g a) (ib : i ∈ hits G Q g b) (ab : a ≠ b) :
    Set.InjOn g (anchors G (univ \ Q) i : Set V) := by
  have u : {a,b} ⊆ seen G g (univ \ Q) i :=
    insert_subset (mem_filter.mp ia).2 (singleton_subset_iff.mpr (mem_filter.mp ib).2)
  have e := card_le_card u
  rw [card_pair ab] at e
  have l := outer q (hit_sub ia)
  have := m.degree_le i
  exact injOn_of_card_image_eq (le_antisymm card_image_le
    ((by unfold degIn at l; omega : (anchors G (univ \ Q) i).card ≤ 2).trans e))

theorem focus (m : Minimum G) (q : G.IsNClique 8 Q) :
    ∃ g b S, Focus G Q S g b := by
  classical
  by_cases all : ∀ f, Good G f (univ \ Q) → Active G Q f → Double G Q f
  · obtain ⟨f,h,k⟩ := Match.rainbow_eight m q
    have d := all f h ⟨Q,Subset.rfl,by rw [q.card_eq]; decide,k⟩
    obtain ⟨b,a,ne,s,t⟩ := d
    exact ⟨f,b,Q,h,by rw [q.card_eq]; decide,by rw [s],k,.inr ⟨rfl,⟨b,a,ne,s,t⟩,all⟩⟩
  push Not at all
  obtain ⟨f,h,⟨T,sub,n,k⟩,nd⟩ := all
  obtain ⟨b,bn,aux⟩ : ∃ b, 7 ≤ (hits G Q f b).card ∧
      (hits G Q f b = Q ∨ ∃ a, a ≠ b ∧ 7 ≤ (hits G Q f b ∩ hits G Q f a).card) := by
    rcases common m q h with ⟨b,e⟩|⟨b,a,ne,t⟩
    · exact ⟨b,by rw [e,q.card_eq]; decide,.inl e⟩
    by_cases e : hits G Q f a = Q
    · exact ⟨a,by rw [e,q.card_eq]; decide,.inl e⟩
    exact ⟨b,t.trans (card_le_card inter_subset_left),.inr ⟨a,ne.symm,t⟩⟩
  by_cases alt : ∃ a, a ≠ b ∧ 7 ≤ (hits G Q f b ∩ hits G Q f a).card
  · obtain ⟨a,ab,many⟩ := alt
    have an := many.trans (card_le_card inter_subset_right)
    by_cases full : hits G Q f a = Q
    · have ne : hits G Q f b ≠ Q := fun eq => nd ⟨a,b,ab,full,eq⟩
      refine ⟨f,a,_,h,many,inter_subset_right,?_,.inl ?_⟩
      · exact fun _ i => injective m q (mem_inter.mp i).2 (mem_inter.mp i).1 ab
      intro c ca cn
      have e := unique m q an (by omega : 6 ≤ (hits G Q f b).card)
        (by omega : 6 ≤ (hits G Q f c).card) ab.symm ca
      subst c
      have lt := card_lt_card (show hits G Q f b ⊂ Q from ⟨hit_sub,fun t =>
        ne (Subset.antisymm hit_sub t)⟩)
      rw [q.card_eq] at lt
      exact ⟨inter_subset_left,by omega⟩
    refine ⟨f,b,_,h,many,inter_subset_left,?_,.inl ?_⟩
    · exact fun _ i => injective m q (mem_inter.mp i).2 (mem_inter.mp i).1 ab
    intro c cb cn
    have e := unique m q bn (by omega : 6 ≤ (hits G Q f a).card)
      (by omega : 6 ≤ (hits G Q f c).card) ab cb
    subst c
    have lt := card_lt_card (show hits G Q f a ⊂ Q from ⟨hit_sub,fun t =>
      full (Subset.antisymm hit_sub t)⟩)
    rw [q.card_eq] at lt
    exact ⟨inter_subset_right,by omega⟩
  have eq := aux.resolve_right alt
  refine ⟨f,b,T,h,n,by rw [eq]; exact sub,k,.inl ?_⟩
  intro a ab ha
  exact (alt ⟨a,ab,by rw [eq,inter_eq_right.mpr hit_sub]; exact ha⟩).elim

end V5.C.Spectrum

end

/-! ## Exchange.B.Pins -/

section
namespace V5.B.Pins
open Finset SimpleGraph BK9 BK9.Reverse BK9.F BK9.K6Free BK9.MuleLists V5.Questions
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q L F X : Finset V} {x y z v : V} {c : V → ℕ}

def Port (G : SimpleGraph V) (Q : Finset V) (v : V) : Prop :=
  ∃ i ∈ Q, G.Adj i v

structure Tie (G : SimpleGraph V) [DecidableRel G.Adj] (Q F L : Finset V) (x y : V) : Prop where
  part : F ∪ L = univ \ Q
  sep : Disjoint F L
  f : ColOn G F 3
  l : ColOn G L 5
  xl : x ∈ L
  yl : y ∈ L
  xy : x ≠ y
  px : Port G Q x
  py : Port G Q y
  eq : ∀ d : V → ℕ, (∀ u ∈ L, d u < 5) → (∀ u ∈ L, ∀ w ∈ L, G.Adj u w → d u ≠ d w) → d x = d y
  dx : degIn G L x ≤ 5
  dy : degIn G L y ≤ 5
  off : ∀ u ∈ L, u ≠ x → u ≠ y → 7 ≤ degIn G L u →
    ∀ d : V → ℕ, (∀ a ∈ L.erase u, d a < 5) →
      (∀ a ∈ L.erase u, ∀ b ∈ L.erase u, G.Adj a b → d a ≠ d b) → d x = d y

structure Blocked (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (x y : V)
    (K : Finset V) : Prop where
  sub : K ⊆ L
  four : G.IsNClique 4 K
  left : ∀ v ∈ K, G.Adj x v
  right : ∀ v ∈ K, G.Adj y v
  cap : ∀ D ⊆ K, 2 ≤ D.card → ∃ v ∈ D, degIn G L v ≤ 6

theorem Tie.block (t : Tie G Q F L x y) (no : ¬ ForcedPair G Q) :
    ∃ K, Blocked G L x y K := by
  classical
  let J := G ⊔ edge x y
  have adj (a b : V) : J.Adj a b ↔ G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
    unfold J
    rw [sup_adj,edge_adj]
    have := t.xy
    grind
  have weak {a b : V} (h : G.Adj a b) : J.Adj a b := (adj a b).mpr (.inl h)
  obtain ⟨c,b,p⟩ := t.l
  have ne : ¬ G.Adj x y := fun h => p _ t.xl _ t.yl h (t.eq c b p)
  have bad : ¬ ColOn J L 5 := by
    rintro ⟨d,e,r⟩
    exact r _ t.xl _ t.yl ((adj _ _).mpr (by simp)) (t.eq d e fun a i b j h => r _ i _ j (weak h))
  have hole : x ∈ removable J L 5 := by
    refine mem_removable.mpr ⟨t.xl,c,fun _ i => b _ (mem_erase.mp i).2,?_⟩
    intro a i u j h
    apply p _ (mem_erase.mp i).2 _ (mem_erase.mp j).2
    exact ((adj a u).mp h).resolve_right (by
      have := (mem_erase.mp i).1
      have := (mem_erase.mp j).1
      grind)
  have cap (u) (hu : u ∈ removable J L 5) : degIn J L u ≤ 6 := by
    obtain ⟨ul,d,e,r⟩ := mem_removable.mp hu
    by_cases ux : u = x
    · subst u
      have s : anchors J L x ⊆ insert y (anchors G L x) := by
        intro v h
        obtain ⟨m,a⟩ := mem_anchors.mp h
        simp only [mem_insert,mem_anchors]
        have := (adj _ _).mp a
        have := t.xy
        grind
      exact (card_le_card s).trans ((card_insert_le ..).trans (Nat.succ_le_succ t.dx))
    by_cases uy : u = y
    · subst u
      have s : anchors J L y ⊆ insert x (anchors G L y) := by
        intro v h
        obtain ⟨m,a⟩ := mem_anchors.mp h
        simp only [mem_insert,mem_anchors]
        have := (adj _ _).mp a
        have := t.xy
        grind
      exact (card_le_card s).trans ((card_insert_le ..).trans (Nat.succ_le_succ t.dy))
    have s : anchors J L u ⊆ anchors G L u := by
      intro v h
      obtain ⟨m,a⟩ := mem_anchors.mp h
      exact mem_anchors.mpr ⟨m,((adj _ _).mp a).resolve_right (by grind)⟩
    refine (card_le_card s).trans (show degIn G L u ≤ 6 from ?_)
    by_contra! hi
    exact r _ (mem_erase.mpr ⟨Ne.symm ux,t.xl⟩) _ (mem_erase.mpr ⟨Ne.symm uy,t.yl⟩)
      ((adj _ _).mpr (by simp)) (t.off u ul ux uy hi d e fun a i w j h => r _ i _ j (weak h))
  have fail : ¬ ∀ K ⊆ L, ¬ J.IsNClique 6 K := fun free =>
    no ⟨F,L,t.part,t.sep,t.f,t.l,x,t.xl,y,t.yl,t.xy,ne,t.px,t.py,J,_,adj,
      bad,⟨x,hole⟩,cap,free⟩
  push Not at fail
  obtain ⟨D,s,k⟩ := fail
  have rep : ¬ Set.InjOn c ↑D := by
    intro i
    have h := card_le_card_of_injOn (s := D) (t := range 5) c
      (fun _ m => mem_range.mpr (b _ (s m))) i
    rw [k.card_eq,card_range] at h
    contradiction
  have both : x ∈ D ∧ y ∈ D := by
    by_contra n
    apply rep
    intro a i u j e
    by_contra au
    have := (adj _ _).mp (k.isClique i j au)
    change a ∈ D at i
    change u ∈ D at j
    exact p _ (s i) _ (s j) (this.resolve_right (by grind)) e
  let K := (D.erase x).erase y
  have sub : K ⊆ D := (erase_subset ..).trans (erase_subset ..)
  have cv (v) (i : v ∈ K) (a) (j : a ∈ D) (n : a ≠ v) : G.Adj a v := by
    obtain ⟨vy,l⟩ := mem_erase.mp i
    have vx := (mem_erase.mp l).1
    exact ((adj _ _).mp (k.isClique j (sub i) n)).resolve_right (by grind)
  refine ⟨K,sub.trans s,⟨fun _ i _ j a => cv _ j _ (sub i) a,?_⟩,
    fun v i => cv v i x both.1 (mem_erase.mp (mem_erase.mp i).2).1.symm,
    fun v i => cv v i y both.2 (mem_erase.mp i).1.symm,?_⟩
  · unfold K
    rw [card_erase_of_mem (mem_erase.mpr ⟨t.xy.symm,both.2⟩),card_erase_of_mem both.1,k.card_eq]

  intro U u two
  by_contra! hi
  have hit (v) (i : v ∈ U) : ∃ w ∈ anchors G L x \ K, c w = c v := by
    have ek := u i
    have vx := (mem_erase.mp (mem_erase.mp ek).2).1
    have vy := (mem_erase.mp ek).1
    by_contra! miss
    have h : ∀ w ∈ anchors G (L.erase v) x, c w ≠ c v := by
      intro w m
      obtain ⟨e,a⟩ := mem_anchors.mp m
      obtain ⟨wv,wl⟩ := mem_erase.mp e
      by_cases wk : w ∈ K
      · exact p _ wl _ (s (sub ek)) (cv _ ek _ (sub wk) wv)
      exact miss _ (mem_sdiff.mpr ⟨mem_anchors.mpr ⟨wl,a⟩,wk⟩)
    obtain ⟨r,q⟩ := update_proper (fun w (m : w ∈ L.erase v) => b _ (mem_erase.mp m).2)
      (fun a i w j => p _ (mem_erase.mp i).2 _ (mem_erase.mp j).2) (b _ (s (sub ek))) h
    have e := t.off v (s (sub ek)) vx vy (hi v i) _ r q
    rw [Function.update_self, Function.update_of_ne t.xy.symm] at e
    exact p _ (s (sub ek)) _ t.yl (cv _ ek _ both.2 vy.symm).symm e
  have sm : (anchors G L x \ K).card ≤ 1 := by
    rw [card_sdiff_of_subset (show K ⊆ anchors G L x from fun v i =>
      mem_anchors.mpr ⟨s (sub i),cv _ i _ both.1 (mem_erase.mp (mem_erase.mp i).2).1.symm⟩)]
    have bnd : (anchors G L x).card ≤ 5 := t.dx
    have d : K.card = 4 := by
      unfold K
      rw [card_erase_of_mem (mem_erase.mpr ⟨t.xy.symm,both.2⟩),card_erase_of_mem both.1,k.card_eq]
    omega
  obtain ⟨a,i,w,j,n⟩ := one_lt_card.mp two
  obtain ⟨z,o,r⟩ := hit a i
  obtain ⟨z',o',r'⟩ := hit w j
  have := card_le_one.mp sm _ o _ o'
  exact p _ (s (sub (u i))) _ (s (sub (u j))) (cv _ (u j) _ (sub (u i)) n)
    (r.symm.trans ((congrArg c this).trans r'))

variable {A B C M D : Finset V} {w : V}

omit [Fintype V] [DecidableEq V] in
theorem Blocked.subx (a : Blocked G L x y A) : A ⊆ anchors G L x :=
  fun _ i => mem_anchors.mpr ⟨a.sub i,a.left _ i⟩

omit [Fintype V] in
theorem Blocked.unique (a : Blocked G L x y A) (b : Blocked G L x z B)
    (h : degIn G L x ≤ 5) (xl : x ∈ L) (yl : y ∈ L) (zl : z ∈ L)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (ny : ¬G.Adj x y) (nz : ¬G.Adj x z) :
    A = B := by
  have sz : (A ∪ B).card ≤ 5 := (card_le_card (union_subset a.subx b.subx)).trans h
  have e := card_union_add_card_inter A B
  rw [a.four.card_eq,b.four.card_eq] at e
  obtain ⟨v,m,d⟩ := a.cap (A ∩ B) inter_subset_left (by omega)
  obtain ⟨i,j⟩ := mem_inter.mp m
  let S : Finset V := {x,y,z}
  have ns : S.card = 3 := by simp [S,xy,xz,yz]
  have sl : S ⊆ L := by simp [S,insert_subset_iff,xl,yl,zl]
  have dj : Disjoint S ((A ∪ B).erase v) := by
    apply Finset.disjoint_left.mpr
    intro u um r
    have ad := (mem_anchors.mp (union_subset a.subx b.subx (mem_erase.mp r).2)).2
    simp only [S,mem_insert,mem_singleton] at um
    rcases um with rfl|rfl|rfl
    · exact ad.ne rfl
    · exact ny ad
    · exact nz ad
  have sd : ∀ u ∈ S, G.Adj v u := by
    intro u um
    simp only [S,mem_insert,mem_singleton] at um
    rcases um with rfl|rfl|rfl
    · exact (a.left _ i).symm
    · exact (a.right _ i).symm
    · exact (b.right _ j).symm
  have h' := (le_degIn_of_subset (G := G) (v := v)
    (union_subset sl ((erase_subset v (A ∪ B)).trans (union_subset a.sub b.sub))) (by
      intro u r
      rcases mem_union.mp r with k|k
      · exact sd u k
      obtain ⟨uv,r⟩ := mem_erase.mp k
      rcases mem_union.mp r with k|k
      · exact a.four.isClique i k uv.symm
      · exact b.four.isClique j k uv.symm)).trans d
  rw [card_union_of_disjoint dj,ns,card_erase_of_mem (mem_union_left B i)] at h'
  have m1 : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by rw [a.four.card_eq]; omega)
  have m2 : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by rw [b.four.card_eq]; omega)
  exact m1.trans m2.symm

theorem Tie.nonadj (t : Tie G Q F L x y) : ¬ G.Adj x y := by
  obtain ⟨d,b,p⟩ := t.l
  exact fun h => p _ t.xl _ t.yl h (t.eq d b p)

theorem four (a : Tie G Q F L x y) (b : Tie G Q F L x z) (e : Tie G Q D M x w)
    (wl : w ∈ L) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w)
    (close : ∀ K ⊆ M, G.IsNClique 4 K → (K \ L).card ≤ 1) :
    ForcedPair G Q := by
  by_contra no
  obtain ⟨A,ha⟩ := a.block no
  obtain ⟨B,hb⟩ := b.block no
  obtain ⟨C,hc⟩ := e.block no
  have eq := ha.unique hb a.dx a.xl a.yl b.yl a.xy b.xy yz a.nonadj b.nonadj
  subst B
  have large := close _ hc.sub hc.four
  have u := card_sdiff_add_card_inter C L
  rw [hc.four.card_eq] at u
  have sub : C ∩ L ⊆ anchors G L x := fun _ h =>
    mem_anchors.mpr ⟨(mem_inter.mp h).2,hc.left _ (mem_inter.mp h).1⟩
  have sz := (card_le_card (union_subset ha.subx sub)).trans a.dx
  have h := card_union_add_card_inter A (C ∩ L)
  rw [ha.four.card_eq] at h
  obtain ⟨v,m,d⟩ := ha.cap (A ∩ (C ∩ L)) inter_subset_left (by omega)
  obtain ⟨i,j⟩ := mem_inter.mp m
  let S : Finset V := {x,y,z,w}
  have ns : S.card = 4 := by simp [S,a.xy,b.xy,e.xy,yz,yw,zw]
  have sl : S ⊆ L := by simp [S,insert_subset_iff,a.xl,a.yl,b.yl,wl]
  have dj : Disjoint S (A.erase v) := by
    apply Finset.disjoint_left.mpr
    intro r rm k
    have ad := ha.left _ (mem_erase.mp k).2
    simp only [S,mem_insert,mem_singleton] at rm
    rcases rm with rfl|rfl|rfl|rfl
    · exact ad.ne rfl
    · exact a.nonadj ad
    · exact b.nonadj ad
    · exact e.nonadj ad
  have h' := (le_degIn_of_subset (G := G) (v := v)
    (union_subset sl ((erase_subset v A).trans ha.sub)) (by
      intro r l
      rcases mem_union.mp l with k|k
      · simp only [S,mem_insert,mem_singleton] at k
        rcases k with rfl|rfl|rfl|rfl
        · exact (ha.left _ i).symm
        · exact (ha.right _ i).symm
        · exact (hb.right _ i).symm
        · exact (hc.right _ (mem_inter.mp j).1).symm
      exact ha.four.isClique i (mem_erase.mp k).2 (mem_erase.mp k).1.symm)).trans d
  rw [card_union_of_disjoint dj,ns,card_erase_of_mem i,ha.four.card_eq] at h'
  contradiction

end V5.B.Pins

end

/-! ## Exchange.B.Palette -/

section
namespace V5.B.Palette
open Finset BK9 BK9.Reverse BK9.F BK9.K6Free BK9.MuleLists V5.Questions V5.B.Pins
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q L F X S U : Finset V} {x y z v i j : V} {c d : V → ℕ} {P R : Finset ℕ} {a b t : ℕ}

def front (Q : Finset V) (c : V → ℕ) (P : Finset ℕ) :=
  (univ \ Q).filter fun v => c v ∈ P

def back (Q : Finset V) (c : V → ℕ) (P : Finset ℕ) :=
  (univ \ Q).filter fun v => c v ∉ P

structure Cut (G : SimpleGraph V) (Q : Finset V) (c : V → ℕ) (P : Finset ℕ) : Prop where
  good : Good G c (univ \ Q)
  sub : P ⊆ range 8
  size : P.card = 3

structure Changes (G : SimpleGraph V) (Q : Finset V) (c : V → ℕ) (P : Finset ℕ)
    (j : V) (a : ℕ) (d : V → ℕ) : Prop where
  good : Good G d (univ \ Q)
  fix : ∀ v ∈ front Q c P, d v = c v
  one : ∀ v ∈ back Q c P, d v ∈ P → ∀ w ∈ back Q c P, d w ∈ P → v = w
  avoid : ∀ v ∈ back Q c P, G.Adj j v → d v ≠ a

def Lock (G : SimpleGraph V) (Q : Finset V) (c : V → ℕ) (P : Finset ℕ)
    (j : V) (a : ℕ) (x y : V) : Prop :=
  ∀ d, Changes G Q c P j a d → d x ∉ P ∧ d y ∉ P ∧ d x = d y

omit [Fintype V] [DecidableRel G.Adj] in
theorem encode {k : ℕ} (n : P.card = k) (h : ∀ w ∈ L, c w ∈ P)
    (p : ∀ u ∈ L, ∀ v ∈ L, G.Adj u v → c u ≠ c v) : ColOn G L k := by
  subst k
  let e := P.equivFin
  refine ⟨fun w => if m : w ∈ L then (e ⟨c w,h _ m⟩).val else 0,?_,?_⟩
  · intro w m
    simp only [dite_eq_left m]
    exact Fin.isLt _
  intro u i v j a r
  simp only [dite_eq_left i,dite_eq_left j] at r
  exact p _ i _ j a (congrArg Subtype.val (e.injective (Fin.ext r)))

omit [DecidableRel G.Adj] in
theorem Cut.parts (k : Cut G Q c P) :
    front Q c P ∪ back Q c P = univ \ Q ∧ Disjoint (front Q c P) (back Q c P) ∧
      ColOn G (front Q c P) 3 ∧ ColOn G (back Q c P) 5 := by
  refine ⟨by ext; simp [front,back]; tauto,disjoint_left.mpr ?_,
    encode (c := c) k.size (fun _ i => (mem_filter.mp i).2)
      (fun _ i _ j => k.good.2 _ (mem_filter.mp i).1 _ (mem_filter.mp j).1),
    encode (c := c) (P := range 8 \ P) ?_ ?_
      (fun _ i _ j => k.good.2 _ (mem_filter.mp i).1 _ (mem_filter.mp j).1)⟩
  · intro v i j
    exact (mem_filter.mp j).2 (mem_filter.mp i).2
  · rw [card_sdiff_of_subset k.sub,k.size,card_range]
  · intro v m
    exact mem_sdiff.mpr ⟨mem_range.mpr (k.good.1 _ (mem_filter.mp m).1),(mem_filter.mp m).2⟩

def Fit (G : SimpleGraph V) (F : Finset V) (c : V → ℕ) (P : Finset ℕ) : Prop :=
  (∀ v ∈ F, c v ∈ P) ∧ (∀ u ∈ F, ∀ v ∈ F, G.Adj u v → c u ≠ c v)

omit [DecidableRel G.Adj] in
theorem Cut.glue (k : Cut G Q c P) (e : V → ℕ) (f : Fit G X e P)
    (ss : front Q c P ⊆ X) (_st : X ⊆ univ \ Q)
    (fix : ∀ w ∈ front Q c P, e w = c w)
    (one : ∀ u ∈ X, u ∈ back Q c P → ∀ w ∈ X, w ∈ back Q c P → u = w)
    (avoid : ∀ u ∈ X, u ∈ back Q c P → G.Adj j u → e u ≠ a)
    (ha : a ∈ P)
    (bd : ∀ w ∈ back Q c P \ X, d w < 5)
    (pr : ∀ u ∈ back Q c P \ X, ∀ w ∈ back Q c P \ X, G.Adj u w → d u ≠ d w) :
    ∃ g, Changes G Q c P j a g ∧ (∀ u ∈ X, g u ∈ P) ∧
      ∀ u ∈ back Q c P \ X, ∀ w ∈ back Q c P \ X, g u = g w → d u = d w := by
  let R := range 8 \ P
  have sz : R.card = 5 := by unfold R; rw [card_sdiff_of_subset k.sub,card_range,k.size]
  let b (u) (m : u ∈ back Q c P \ X) : Fin R.card := ⟨d u,sz.symm ▸ bd u m⟩
  let g := fun u => if m : u ∈ back Q c P \ X then (R.equivFin.symm (b u m)).val else e u
  have rt (u) (m : u ∈ back Q c P \ X) : g u ∈ R := by
    simp only [g,dite_eq_left m]; exact Subtype.property _
  have lt (u) (m : u ∈ X) : g u = e u := dite_eq_right (fun h => (mem_sdiff.mp h).2 m)
  have ip (u) (m : u ∈ X) : g u ∈ P := (lt _ m).symm ▸ f.1 _ m
  have rest (u) (m : u ∈ univ \ Q) (n : u ∉ X) : u ∈ back Q c P \ X :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨m,fun h => n (ss (mem_filter.mpr ⟨m,h⟩))⟩,n⟩
  have stay (u) (m : u ∈ back Q c P) (h : g u ∈ P) : u ∈ X :=
    by_contra fun n => (mem_sdiff.mp (rt u (rest u (mem_filter.mp m).1 n))).2 h
  have same (u) (i : u ∈ back Q c P \ X) (w) (l : w ∈ back Q c P \ X)
      (h : g u = g w) : d u = d w := by
    simp only [g,dite_eq_left i,dite_eq_left l] at h
    exact congrArg Fin.val (R.equivFin.symm.injective (Subtype.ext h))
  refine ⟨g,⟨⟨?_,?_⟩,fun w m => (lt _ (ss m)).trans (fix _ m),
    fun u i h w l h' => one _ (stay _ i h) i _ (stay _ l h') l,?_⟩,ip,same⟩
  · intro u i
    by_cases h : u ∈ X
    · exact mem_range.mp (k.sub (ip _ h))
    exact mem_range.mp (mem_sdiff.mp (rt _ (rest _ i h))).1
  · intro u i w l ad eq
    by_cases h : u ∈ X
    · by_cases h' : w ∈ X
      · rw [lt _ h,lt _ h'] at eq
        exact f.2 _ h _ h' ad eq
      exact (mem_sdiff.mp (rt _ (rest _ l h'))).2 (eq ▸ ip _ h)
    by_cases h' : w ∈ X
    · exact (mem_sdiff.mp (rt _ (rest _ i h))).2 (eq.symm ▸ ip _ h')
    exact pr _ (rest _ i h) _ (rest _ l h') ad (same _ (rest _ i h) _ (rest _ l h') eq)
  intro u i ad eq
  have h := stay _ i (eq.symm ▸ ha)
  exact avoid u h i ad ((lt _ h).symm.trans eq)

omit [DecidableRel G.Adj] in
theorem Cut.fit (k : Cut G Q c P) : Fit G (front Q c P) c P :=
  ⟨fun _ h => (mem_filter.mp h).2, fun _ i _ l => k.good.2 _ (mem_filter.mp i).1 _ (mem_filter.mp l).1⟩

theorem Cut.shift (k : Cut G Q c P) (m : Minimum G) (jq : j ∈ Q)
    (ha : a ∈ P) (u : v ∈ back Q c P)
    (hi : 7 ≤ degIn G (back Q c P) v ∨
      (6 ≤ degIn G (back Q c P) v ∧ Port G Q v ∧ ¬ G.Adj j v))
    (bd : ∀ w ∈ (back Q c P).erase v, d w < 5)
    (pr : ∀ l ∈ (back Q c P).erase v, ∀ w ∈ (back Q c P).erase v, G.Adj l w → d l ≠ d w) :
    ∃ g, Changes G Q c P j a g ∧ g v ∈ P ∧
      ∀ l ∈ (back Q c P).erase v, ∀ w ∈ (back Q c P).erase v, g l = g w → d l = d w := by
  let H := front Q c P
  let T := back Q c P
  have nh : v ∉ H := disjoint_right.mp k.parts.2.1 u
  let B := seen G c H v
  have small : B.card ≤ degIn G H v := card_seen_le ..
  have cap := MuleLemmas.deg_compl m.childMinimal Q v
  rw [← k.parts.1,degIn_union k.parts.2.1] at cap
  change degIn G H v + degIn G T v + degIn G Q v ≤ 9 at cap
  have big (p : Port G Q v) : 0 < degIn G Q v := by
    obtain ⟨i,r,h⟩ := p
    exact degIn_pos_iff.mpr ⟨i,r,h.symm⟩
  have sz := k.size
  have pick : ∃ t ∈ P, t ∉ B ∧ (G.Adj j v → t ≠ a) := by
    by_cases ad : G.Adj j v
    · have := big ⟨j,jq,ad⟩
      have bound : 7 ≤ degIn G T v := hi.resolve_right fun h => h.2.2 ad
      have := card_insert_le a B
      obtain ⟨t,p,r⟩ := exists_mem_notMem_of_card_lt_card (show (insert a B).card < P.card by omega)
      exact ⟨t,p,fun i => r (mem_insert_of_mem i),fun _ e => r (mem_insert.mpr (.inl e))⟩
    have l : B.card < P.card := by
      rcases hi with h|⟨h,p,_⟩
      · change 7 ≤ degIn G T v at h; omega
      change 6 ≤ degIn G T v at h
      have := big p
      omega
    obtain ⟨t,p,r⟩ := exists_mem_notMem_of_card_lt_card l
    exact ⟨t,p,r,fun h => (ad h).elim⟩
  obtain ⟨t,p,r,avoid⟩ := pick
  let e := Function.update c v t
  have f : Fit G (insert v H) e P := by
    have ext := extend_one (k.good.mono (show H ⊆ univ \ Q from filter_subset ..))
      nh (mem_range.mp (k.sub p)) r
    refine ⟨?_,ext.2⟩
    intro w h
    by_cases n : w = v
    · simpa [e,n] using p
    rw [show e w = c w from Function.update_of_ne n ..]
    exact k.fit.1 _ ((mem_insert.mp h).resolve_left n)
  have only (w) (h : w ∈ insert v H) (l : w ∈ T) : w = v :=
    (mem_insert.mp h).resolve_right (disjoint_right.mp k.parts.2.1 l)
  have ee : T \ insert v H = T.erase v := by
    ext w
    simp only [mem_sdiff,mem_insert,mem_erase]
    have n : w ∈ T → w ∉ H := fun i => disjoint_right.mp k.parts.2.1 i
    tauto
  obtain ⟨g,q,i,o⟩ := k.glue e f (subset_insert ..)
    (insert_subset (mem_filter.mp u).1 (filter_subset ..))
    (fun w i => Function.update_of_ne (show w ≠ v by rintro rfl; contradiction) ..)
    (fun w i l z r s => (only _ i l).trans (only _ r s).symm)
    (by intro w i l; rw [only _ i l,show e v = t from Function.update_self ..]; exact avoid)
    ha (d := d) (ee.symm ▸ bd) (ee.symm ▸ pr)
  exact ⟨g,q,i _ (mem_insert_self ..),by rw [← ee]; exact o⟩

theorem tie (k : Cut G Q c P) (m : Minimum G) (jq : j ∈ Q) (ha : a ∈ P)
    (xl : x ∈ back Q c P) (yl : y ∈ back Q c P) (ne : x ≠ y) (px : Port G Q x)
    (py : Port G Q y) (nx : ¬G.Adj j x) (ny : ¬G.Adj j y)
    (h : Lock G Q c P j a x y) : Tie G Q (front Q c P) (back Q c P) x y := by
  obtain ⟨un,sp,fc,lc⟩ := k.parts
  refine ⟨un,sp,fc,lc,xl,yl,ne,px,py,?_,?_,?_,?_⟩
  · intro d b r
    have ee : back Q c P \ front Q c P = back Q c P := sdiff_eq_self_of_disjoint sp.symm
    obtain ⟨g,q,_,o⟩ := k.glue c k.fit Subset.rfl (filter_subset ..)
      (fun _ _ => rfl) (fun _ i l => (disjoint_left.mp sp i l).elim)
      (fun _ i l => (disjoint_left.mp sp i l).elim) ha (d := d)
      (by rw [ee]; exact b) (by rw [ee]; exact r)
    rw [ee] at o
    exact o x xl y yl (h g q).2.2
  · by_contra! hi
    obtain ⟨d,b,r⟩ := lc.mono (erase_subset x _)
    obtain ⟨g,q,i,_⟩ := k.shift m jq ha xl (.inr ⟨hi,px,nx⟩) b r
    exact (h g q).1 i
  · by_contra! hi
    obtain ⟨d,b,r⟩ := lc.mono (erase_subset y _)
    obtain ⟨g,q,i,_⟩ := k.shift m jq ha yl (.inr ⟨hi,py,ny⟩) b r
    exact (h g q).2.1 i
  intro v u vx vy hi d b r
  obtain ⟨g,q,_,o⟩ := k.shift m jq ha u (.inl hi) b r
  exact o _ (mem_erase.mpr ⟨vx.symm,xl⟩) _ (mem_erase.mpr ⟨vy.symm,yl⟩) (h g q).2.2

omit [DecidableRel G.Adj] in
theorem close (k : Cut G Q c P) (diff : (P \ R).card ≤ 1)
    (K : Finset V) (s : K ⊆ back Q c R) (h : G.IsNClique 4 K) :
    (K \ back Q c P).card ≤ 1 := by
  refine (card_le_card_of_injOn (t := P \ R) c ?_ ?_).trans diff
  · intro v i
    obtain ⟨m,n⟩ := mem_sdiff.mp i
    obtain ⟨u,r⟩ := mem_filter.mp (s m)
    exact mem_sdiff.mpr ⟨by_contra fun z => n (mem_filter.mpr ⟨u,z⟩),r⟩
  intro v i w l e
  have vi := (mem_sdiff.mp i).1
  have wi := (mem_sdiff.mp l).1
  exact by_contra fun n => k.good.2 _ (mem_filter.mp (s vi)).1 _
    (mem_filter.mp (s wi)).1 (h.isClique vi wi n) e

end V5.B.Palette

end

/-! ## Exchange.C.Binding -/

section
namespace V5.C.Binding

open BK9 BK9.F BK9.MuleLists BK9.MuleLemmas BK9.Reverse Finset Spectrum B.Pins B.Palette

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q S T : Finset V} {g f : V → ℕ} {a b c : ℕ} {i j k x y z : V} {P : Finset ℕ}

theorem one_row (m : Minimum G) (q : G.IsNClique 8 Q)
    (h : Changes G Q g P j a f) :
    ∃ D ⊆ Q, D.card ≤ 1 ∧ ∀ i ∈ Q, i ∉ D →
      ∀ w ∈ anchors G (univ \ Q) i, f w ∈ P → g w ∈ P := by
  classical
  by_cases e : ∃ z ∈ back Q g P, f z ∈ P
  · obtain ⟨z,zb,zp⟩ := e
    refine ⟨anchors G Q z,filter_subset ..,
      m.childMinimal.degIn_eight_le_one Q q z (mem_sdiff.mp (mem_filter.mp zb).1).2,?_⟩
    intro i iq n w hw p
    by_contra np
    obtain ⟨wr,ad⟩ := mem_anchors.mp hw
    have eq := h.one _ zb zp w (mem_filter.mpr ⟨wr,np⟩) p
    subst w
    exact n (mem_anchors.mpr ⟨iq,ad.symm⟩)
  exact ⟨∅,empty_subset _,by simp,fun _ _ _ w hw p => by_contra fun np =>
    e ⟨w,mem_filter.mpr ⟨(mem_anchors.mp hw).1,np⟩,p⟩⟩

theorem growth (m : Minimum G) (q : G.IsNClique 8 Q)
    (h : Changes G Q g P j a f) (cp : c ∈ P) :
    (hits G Q f c).card ≤ (hits G Q g c).card + 1 := by
  obtain ⟨D,_,n,old⟩ := one_row m q h
  have sub : hits G Q f c ⊆ hits G Q g c ∪ D := by
    intro i hi
    obtain ⟨iq,hc⟩ := mem_filter.mp hi
    by_cases d : i ∈ D
    · exact mem_union_right _ d
    obtain ⟨v,vr,e,vc⟩ := mem_seen.mp hc
    have gp := old i iq d v (mem_anchors.mpr ⟨vr,e⟩) (vc.symm ▸ cp)
    exact mem_union_left _ (mem_filter.mpr ⟨iq,mem_seen.mpr
      ⟨v,vr,e,(h.fix _ (mem_filter.mpr ⟨vr,gp⟩)).symm.trans vc⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left n _))

theorem stable (m : Minimum G) (q : G.IsNClique 8 Q)
    (u : Spectrum.Focus G Q Q g b)
    (h : Changes G Q g P j a f) (ap : a ∈ P) (bp : b ∉ P)
    (full : hits G Q g a = Q) : Spectrum.Active G Q f := by
  obtain ⟨D,_,n,old⟩ := one_row m q h
  refine ⟨Q \ D,sdiff_subset,?_,?_⟩
  · have t := card_le_card_sdiff_add_card (s := Q) (t := D)
    rw [q.card_eq] at t
    omega
  intro r hr
  obtain ⟨rq,nz⟩ := mem_sdiff.mp hr
  obtain ⟨t,tr,rt,tb⟩ := mem_seen.mp (mem_filter.mp (u.sub rq)).2
  obtain ⟨s,sr,rs,sa⟩ := mem_seen.mp (mem_filter.mp
    (show r ∈ hits G Q g a by rw [full]; exact rq)).2
  have no : f t ∉ P := fun p => bp (tb ▸ old r rq nz _ (mem_anchors.mpr ⟨tr,rt⟩) p)
  have yes : f s ∈ P := by rw [h.fix s (mem_filter.mpr ⟨sr,sa.symm ▸ ap⟩),sa]; exact ap
  exact Spectrum.injective m q (g := f) (a := f t) (b := f s)
    (mem_filter.mpr ⟨rq,mem_seen.mpr ⟨t,tr,rt,rfl⟩⟩)
    (mem_filter.mpr ⟨rq,mem_seen.mpr ⟨s,sr,rs,rfl⟩⟩) (fun eq => no (eq.symm ▸ yes))

structure Frame (G : SimpleGraph V) [DecidableRel G.Adj] (Q S T : Finset V)
    (g : V → ℕ) (b : ℕ) (j : V) : Prop where
  spec : Spectrum.Focus G Q S g b
  jq : j ∈ Q
  js : j ∉ T
  sub : T ⊆ S
  size : T.card = 4
  guard : ∀ c, c ≠ b → 6 ≤ (hits G Q g c).card →
    T ⊆ hits G Q g c ∧ (j ∉ hits G Q g c ∨ hits G Q g c = Q)

theorem frame (m : Minimum G) (q : G.IsNClique 8 Q) :
    ∃ g b S T j, Frame G Q S T g b j := by
  obtain ⟨g,b,S,u⟩ := Spectrum.focus m q
  have sq := u.sub.trans hit_sub
  have sn := u.many
  have hn := sn.trans (card_le_card u.sub)
  by_cases e : ∃ a, a ≠ b ∧ 6 ≤ (hits G Q g a).card
  · obtain ⟨a,ab,an⟩ := e
    have l := card_le_card (union_subset sq (hit_sub (G := G) (g := g) (a := a)))
    rw [q.card_eq] at l
    have := card_union_add_card_inter S (hits G Q g a)
    obtain ⟨T,t,n⟩ := exists_subset_card_eq (show 4 ≤ (S ∩ hits G Q g a).card by omega)
    have th := t.trans inter_subset_right
    obtain ⟨j,jq,jt,hj⟩ : ∃ j ∈ Q, j ∉ T ∧ (j ∉ hits G Q g a ∨ hits G Q g a = Q) := by
      by_cases eq : hits G Q g a = Q
      · obtain ⟨j,jq,jt⟩ := exists_mem_notMem_of_card_lt_card
          (show T.card < Q.card by rw [n,q.card_eq]; decide)
        exact ⟨j,jq,jt,.inr eq⟩
      obtain ⟨j,jq,ja⟩ := not_subset.mp (show ¬Q ⊆ hits G Q g a from
        fun s => eq (Subset.antisymm hit_sub s))
      exact ⟨j,jq,fun h => ja (th h),.inl ja⟩
    refine ⟨g,b,S,T,j,u,jq,jt,t.trans inter_subset_left,n,?_⟩
    intro c cb cn
    rw [Spectrum.unique m q hn cn an cb ab]
    exact ⟨th,hj⟩
  obtain ⟨T,t,n⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
  obtain ⟨j,jq,jt⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < Q.card by rw [n,q.card_eq]; decide)
  exact ⟨g,b,S,T,j,u,jq,jt,t,n,fun c cb cn => (e ⟨c,cb,cn⟩).elim⟩

theorem Frame.choose (m : Minimum G) (q : G.IsNClique 8 Q) (r : Frame G Q S T g b j)
    (cut : Cut G Q g P) (bp : b ∉ P) :
    ∃ a ∈ P, ∀ c ∈ P, 6 ≤ (hits G Q g c).card → c = a := by
  by_cases e : ∃ a ∈ P, 6 ≤ (hits G Q g a).card
  · obtain ⟨a,ap,an⟩ := e
    exact ⟨a,ap,fun c cp cn => Spectrum.unique m q
      (r.spec.many.trans (card_le_card r.spec.sub)) cn an
      (fun e => bp (e ▸ cp)) (fun e => bp (e ▸ ap))⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < P.card by rw [cut.size]; decide)
  exact ⟨a,ha,fun c cp cn => (e ⟨c,cp,cn⟩).elim⟩

theorem Frame.heavy (m : Minimum G) (q : G.IsNClique 8 Q) (r : Frame G Q S T g b j)
    (bp : b ∉ P) (ap : a ∈ P)
    (pick : ∀ c ∈ P, 6 ≤ (hits G Q g c).card → c = a)
    (h : Changes G Q g P j a f) (cp : c ∈ P) (cn : 7 ≤ (hits G Q f c).card) :
    c = a ∧ (T ⊆ hits G Q f c ∨ Double G Q f) ∧
      (hits G Q f c = Q → Double G Q f) := by
  have n := growth m q h cp
  have l : 6 ≤ (hits G Q g c).card := by omega
  have ca := pick _ cp l
  subst c
  have ab : a ≠ b := fun e => bp (e ▸ ap)
  rcases (r.guard a ab l).2 with miss|full
  · have jn : j ∉ hits G Q f a := by
      intro i
      obtain ⟨w,wr,e,wa⟩ := mem_seen.mp (mem_filter.mp i).2
      have wp : g w ∈ P := by_contra fun np => h.avoid _ (mem_filter.mpr ⟨wr,np⟩) e wa
      exact miss (mem_filter.mpr ⟨r.jq,mem_seen.mpr ⟨w,wr,e,
        (h.fix _ (mem_filter.mpr ⟨wr,wp⟩)).symm.trans wa⟩⟩)
    have eq := eq_of_subset_of_card_le (insert_subset r.jq (hit_sub (G := G) (g := f) (a := a)))
      (by rw [q.card_eq,card_insert_of_notMem jn]; omega)
    refine ⟨rfl,.inl ?_,fun e => (jn (e.symm ▸ r.jq)).elim⟩
    intro v hv
    have vq := hit_sub (r.spec.sub (r.sub hv))
    rw [← eq] at vq
    exact (mem_insert.mp vq).resolve_left (fun e => r.js (e ▸ hv))
  have d : Double G Q f := by
    rcases r.spec.law with law|⟨eq,_,all⟩
    · have k := (law a ab (by rw [full,q.card_eq]; decide)).2
      rw [full,q.card_eq] at k
      contradiction
    subst S
    exact all f h.good (stable m q r.spec h ap bp full)
  exact ⟨rfl,.inr d,fun _ => d⟩

theorem Frame.lock (m : Minimum G) (q : G.IsNClique 8 Q) (r : Frame G Q S T g b j)
    (bp : b ∉ P) (ap : a ∈ P)
    (pick : ∀ c ∈ P, 6 ≤ (hits G Q g c).card → c = a)
    (ik : i ≠ k) (it : i ∈ T) (kt : k ∈ T)
    (lx : ∀ v ∈ anchors G (univ \ Q) i, v ≠ x → g v ∈ P)
    (ly : ∀ v ∈ anchors G (univ \ Q) k, v ≠ y → g v ∈ P) :
    B.Palette.Lock G Q g P j a x y := by
  intro f h
  have heavy (c) := r.heavy m q bp ap pick h (c := c)
  have selected {w v} (l : ∀ u ∈ anchors G (univ \ Q) w, u ≠ v → g u ∈ P)
      {d : ℕ} (dn : d ∉ P) (dc : w ∈ hits G Q f d) : f v = d := by
    obtain ⟨t,tr,e,rfl⟩ := mem_seen.mp (mem_filter.mp dc).2
    by_cases eq : t = v
    · rw [eq]
    have tp := l t (mem_anchors.mpr ⟨tr,e⟩) eq
    exact (dn (by rw [h.fix t (mem_filter.mpr ⟨tr,tp⟩)]; exact tp)).elim
  have tq := r.sub.trans (r.spec.sub.trans hit_sub)
  have two (d : Double G Q f) : ∃ t, t ∉ P ∧ T ⊆ hits G Q f t := by
    obtain ⟨u,v,ne,hu,hv⟩ := d
    by_cases up : u ∈ P
    · have vp : v ∉ P := fun vp => ne
        ((heavy u up (by rw [hu,q.card_eq]; decide)).1.trans
          (heavy v vp (by rw [hv,q.card_eq]; decide)).1.symm)
      exact ⟨v,vp,by rw [hv]; exact tq⟩
    exact ⟨u,up,by rw [hu]; exact tq⟩
  obtain ⟨t,tn,sub⟩ : ∃ t, t ∉ P ∧ T ⊆ hits G Q f t := by
    rcases Spectrum.common m q h.good with ⟨t,ht⟩|⟨u,v,ne,n⟩
    · by_cases tp : t ∈ P
      · exact two ((heavy t tp (by rw [ht,q.card_eq]; decide)).2.2 ht)
      exact ⟨t,tp,by rw [ht]; exact tq⟩
    let D := hits G Q f u ∩ hits G Q f v
    have dq : D ⊆ Q := inter_subset_left.trans hit_sub
    have un := n.trans (card_le_card inter_subset_left)
    have vn := n.trans (card_le_card inter_subset_right)
    have take {u v} (up : u ∈ P) (vp : v ∉ P)
        (n : 7 ≤ (hits G Q f u ∩ hits G Q f v).card) :
        ∃ t, t ∉ P ∧ T ⊆ hits G Q f t := by
      have un := n.trans (card_le_card inter_subset_left)
      by_cases full : hits G Q f u = Q
      · exact two ((heavy u up un).2.2 full)
      have lt := card_lt_card (show hits G Q f u ⊂ Q from ⟨hit_sub,fun t =>
        full (Subset.antisymm hit_sub t)⟩)
      rw [q.card_eq] at lt
      rcases (heavy u up un).2.1 with incl|d
      · have e : hits G Q f u ∩ hits G Q f v = hits G Q f u :=
          eq_of_subset_of_card_le inter_subset_left (by omega)
        exact ⟨v,vp,incl.trans (inter_eq_left.mp e)⟩
      exact two d
    by_cases up : u ∈ P
    · exact take up (fun vp => ne ((heavy u up un).1.trans (heavy v vp vn).1.symm)) n
    by_cases vp : v ∈ P
    · exact take vp up (by rw [inter_comm]; exact n)
    have ii : i ∉ D := fun ii => ne
      ((selected lx up (mem_inter.mp ii).1).symm.trans (selected lx vp (mem_inter.mp ii).2))
    have kk : k ∉ D := fun kk => ne
      ((selected ly up (mem_inter.mp kk).1).symm.trans (selected ly vp (mem_inter.mp kk).2))
    have cnt := card_le_card (insert_subset (tq it) (insert_subset (tq kt) dq))
    rw [card_insert_of_notMem (by simp [ik,ii]),card_insert_of_notMem kk,q.card_eq] at cnt
    change 7 ≤ D.card at n
    omega
  rw [selected lx tn (sub it),selected ly tn (sub kt)]
  exact ⟨tn,tn,rfl⟩

theorem separate (m : Minimum G) (q : G.IsNClique 8 Q)
    (iq : i ∈ Q) (kq : k ∈ Q) (ik : i ≠ k) (ix : x ∈ anchors G (univ \ Q) i) :
    ¬ G.Adj k x := by
  obtain ⟨xr,e⟩ := mem_anchors.mp ix
  exact fun kx => ik (card_le_one.mp
    (m.childMinimal.degIn_eight_le_one Q q x (mem_sdiff.mp xr).2)
    i (mem_anchors.mpr ⟨iq,e.symm⟩) k (mem_anchors.mpr ⟨kq,kx.symm⟩))

theorem Frame.tie (m : Minimum G) (q : G.IsNClique 8 Q) (r : Frame G Q S T g b j)
    (cut : Cut G Q g P) (bp : b ∉ P)
    (ik : i ≠ k) (it : i ∈ T) (kt : k ∈ T)
    (ix : x ∈ anchors G (univ \ Q) i) (ky : y ∈ anchors G (univ \ Q) k)
    (xb : g x = b) (yb : g y = b)
    (li : (seen G g (univ \ Q) i).erase b ⊆ P)
    (lk : (seen G g (univ \ Q) k).erase b ⊆ P) :
    Tie G Q (front Q g P) (back Q g P) x y := by
  have iq := hit_sub (r.spec.sub (r.sub it))
  have kq := hit_sub (r.spec.sub (r.sub kt))
  have other {w v} (wt : w ∈ T) (wv : v ∈ anchors G (univ \ Q) w) (vb : g v = b)
      (l : (seen G g (univ \ Q) w).erase b ⊆ P) :
      ∀ u ∈ anchors G (univ \ Q) w, u ≠ v → g u ∈ P := by
    intro u hu ne
    exact l (mem_erase.mpr ⟨fun e => ne (r.spec.inj _ (r.sub wt) hu wv (e.trans vb.symm)),
      mem_image_of_mem g hu⟩)
  obtain ⟨a,ap,pick⟩ := r.choose m q cut bp
  refine B.Palette.tie cut m r.jq ap
    (mem_filter.mpr ⟨(mem_anchors.mp ix).1,by rw [xb]; exact bp⟩)
    (mem_filter.mpr ⟨(mem_anchors.mp ky).1,by rw [yb]; exact bp⟩)
    (fun e => separate m q iq kq ik ix (e.symm ▸ (mem_anchors.mp ky).2))
    ⟨i,iq,(mem_anchors.mp ix).2⟩ ⟨k,kq,(mem_anchors.mp ky).2⟩
    (separate m q iq r.jq (fun e => r.js (e ▸ it)) ix)
    (separate m q kq r.jq (fun e => r.js (e ▸ kt)) ky)
    (r.lock m q bp ap pick ik it kt (other it ix xb li) (other kt ky yb lk))

theorem exterior_eight (m : Minimum G) (q : G.IsNClique 8 Q) : Questions.ForcedPair G Q := by
  obtain ⟨g,b,S,T,j,r⟩ := frame m q
  obtain ⟨i,it⟩ := card_pos.mp (show 0 < T.card by rw [r.size]; decide)
  obtain ⟨k,l,p,kl,kp,lp,eq⟩ := card_eq_three.mp (show (T.erase i).card = 3 by
    rw [card_erase_of_mem it,r.size])
  obtain ⟨ki,kt⟩ := mem_erase.mp (show k ∈ T.erase i by rw [eq]; simp)
  obtain ⟨li,lt⟩ := mem_erase.mp (show l ∈ T.erase i by rw [eq]; simp)
  obtain ⟨pi,pt⟩ := mem_erase.mp (show p ∈ T.erase i by rw [eq]; simp)
  let A := fun w => (seen G g (univ \ Q) w).erase b
  let H := (range 8).erase b
  have hn : 3 ≤ H.card := by
    unfold H
    by_cases h : b ∈ range 8
    · rw [card_erase_of_mem h,card_range]; decide
    rw [erase_eq_of_notMem h,card_range]; decide
  have info (w) (wt : w ∈ T) : A w ⊆ H ∧ (A w).card ≤ 1 ∧
      ∃ v ∈ anchors G (univ \ Q) w, g v = b := by
    obtain ⟨wq,hb⟩ := mem_filter.mp (r.spec.sub (r.sub wt))
    refine ⟨?_,?_,mem_image.mp hb⟩
    · intro a ha
      obtain ⟨ab,av⟩ := mem_erase.mp ha
      obtain ⟨v,vr,_,rfl⟩ := mem_seen.mp av
      exact mem_erase.mpr ⟨ab,mem_range.mpr (r.spec.good.1 _ vr)⟩
    unfold A
    rw [card_erase_of_mem hb]
    have := width (g := g) m q wq
    omega
  obtain ⟨si,ni,x,ix,xb⟩ := info _ it
  obtain ⟨sk,nk,y,ky,yb⟩ := info _ kt
  obtain ⟨sl,nl,z,lz,zb⟩ := info _ lt
  obtain ⟨sp,np,w,pw,wb⟩ := info _ pt
  obtain ⟨P,sP,ph,p3⟩ := exists_subsuperset_card_eq (union_subset (union_subset si sk) sl)
    (by have := card_union_le (A i ∪ A k) (A l); have := card_union_le (A i) (A k); omega :
      (A i ∪ A k ∪ A l).card ≤ 3) hn
  obtain ⟨U,u,up,u2⟩ := exists_subsuperset_card_eq
    (show A i ⊆ P from subset_union_left.trans (subset_union_left.trans sP))
    (by omega : (A i).card ≤ 2) (by omega)
  obtain ⟨R,sR,rh,r3⟩ := exists_subsuperset_card_eq (union_subset (up.trans ph) sp)
    ((card_union_le ..).trans (by omega : U.card + (A p).card ≤ 3)) hn
  have diff : (P \ R).card ≤ 1 := by
    have e := card_sdiff_add_card_inter P R
    have := card_le_card (subset_inter up (subset_union_left.trans sR))
    omega
  have bp : b ∉ P := fun h => (mem_erase.mp (ph h)).1 rfl
  have br : b ∉ R := fun h => (mem_erase.mp (rh h)).1 rfl
  have cp : Cut G Q g P := ⟨r.spec.good,ph.trans (erase_subset ..),p3⟩
  have cr : Cut G Q g R := ⟨r.spec.good,rh.trans (erase_subset ..),r3⟩
  have neq {v t d e} (vt : v ∈ T) (dt : d ∈ T) (vd : v ≠ d)
      (h : t ∈ anchors G (univ \ Q) v) (g : e ∈ anchors G (univ \ Q) d) : t ≠ e :=
    fun he => separate m q (hit_sub (r.spec.sub (r.sub vt))) (hit_sub (r.spec.sub (r.sub dt)))
      vd h (he.symm ▸ (mem_anchors.mp g).2)
  exact B.Pins.four
    (r.tie m q cp bp ki.symm it kt ix ky xb yb (u.trans up)
      (subset_union_right.trans (subset_union_left.trans sP)))
    (r.tie m q cp bp li.symm it lt ix lz xb zb (u.trans up) (subset_union_right.trans sP))
    (r.tie m q cr br pi.symm it pt ix pw xb wb (u.trans (subset_union_left.trans sR))
      (subset_union_right.trans sR))
    (mem_filter.mpr ⟨(mem_anchors.mp pw).1,by rw [wb]; exact bp⟩)
    (neq kt lt kl ky lz) (neq kt pt kp ky pw) (neq lt pt lp lz pw) (B.Palette.close cp diff)

end V5.C.Binding

end

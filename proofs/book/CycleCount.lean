import CycleRequests

/-! # Count arbitrary mixtures of low fours and wide cycles -/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition
open ThreeEdges.Fours ThreeEdges.Bits ThreeEdges.Cut
open scoped Classical
variable {V : Type} [DecidableEq V] {S L D H U : Finset V}
  {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem one_plan (inc : U ⊆ H) (size : 2 ≤ U.card)
    (free : U.card = 2 → CliqueOn G U) {ok : (V → ℕ) → Prop}
    (win : ∀ c : V → ℕ, (∀ v ∈ H, c v < 4) → SplitColours U c → ok c) :
    Plan G H U ok (fun i => if i then ∅ else U) := by
  refine ⟨fun x => by simp,by simp,by simp,?_⟩
  intro Y _ c i _ x a
  cases i
  · exact ⟨U,inc,a,size,fun _ => free,fun d k _ => win d k⟩
  simp at a

noncomputable def price (G : SimpleGraph V) (D : Finset V) : ℕ :=
  if FourTree G D then 1 else 2

variable [Fintype V]

theorem request_plan (m : Core G S) (big : 5 < S.card) (ls : L ⊆ lo G S)
    (large : 3 ≤ (S \ L).card)
    (parts : ∀ D, Component G L D → FourTree G D ∨ Wide G (S \ L) D)
    (e : Request G (S \ L) L) :
    ∃ F, Plan G (S \ L) (request G (S \ L) L e) (satisfied G S L e) F ∧
      ((if Live (F false) (S \ L) then 1 else 0) + (if Live (F true) (S \ L) then 1 else 0) : ℕ)
        ≤ Sum.elim (fun _ => 1) (fun t : Row G L => price G t.val) e := by
  cases e with
  | inl q =>
    obtain ⟨inc,k,cl⟩ := old_iff.mp q.property
    refine ⟨_,one_plan inc k.ge (fun _ => cl) (fun _ _ h => h),?_⟩
    simp [Live]
    split <;> decide
  | inr t =>
    by_cases tree : FourTree G t.val
    · have inc : ports G (S \ L) t.val ⊆ S \ L := filter_subset ..
      have free : (ports G (S \ L) t.val).card = 2 → CliqueOn G (ports G (S \ L) t.val) :=
        fun h => by have := ports_three m ls t.property large;omega
      refine ⟨_,one_plan inc (ports_two m big ls t.property) free ?_,?_⟩
      · rintro c k ⟨x,a,y,b,n⟩
        exact of_not_not fun bad => n (tree_block ls t.property tree c k bad x a y b)
      simp [Live,price,tree]
      split <;> decide
    obtain ⟨F,u⟩ := cycle_plan m ls t.property ((parts _ t.property).resolve_left tree)
    refine ⟨F,u,?_⟩
    simp only [Sum.elim_inr,price,ite_eq_right tree]
    split_ifs <;> decide

theorem mixed_toll (m : Core G S) (big : 5 < S.card) (ls : L ⊆ lo G S)
    (large : 3 ≤ (S \ L).card)
    (parts : ∀ D, Component G L D → FourTree G D ∨ Wide G (S \ L) D) :
    crossing G L (S \ L) + 2 ≤ (hi G S).card + 2 * ∑ t : Row G L, price G t.val := by
  classical
  let H := S \ L
  let T := Request G H L
  let P := request G H L
  choose F plan bound using request_plan m big ls large parts
  let R := fun e : T × Bool => F e.1 e.2
  have tests : Tests G H R (satisfied G S L) := by
    refine ⟨?_,fun t => (plan t).apart,fun t => (plan t).both,fun Y s c t => (plan t).one Y s c⟩
    intro p x a
    have u : x ∈ P p.1 := ((plan p.1).cover x).mpr ⟨p.2,a⟩
    rcases p with ⟨q|t,i⟩
    · exact (old_iff.mp q.property).1 u
    exact (mem_filter.mp u).1
  have need : 2 * H.card < (touched R H).card := by
    by_contra! few
    obtain ⟨Y,s,pos,f,inj,hit⟩ := peel (card_pos.mp (by omega : 0 < (S \ L).card)) few
    have base (W) (w : W ⊆ H) (k : W.card = 5) (cl : CliqueOn G W) : False :=
      big.ne (k.symm.trans (congrArg card (m.crit.five_eq (w.trans sdiff_subset) k cl)))
    apply no_extension m ls s pos
    intro c pre
    obtain ⟨d,k,b,u⟩ := tests.recolour base s f inj hit c pre
    refine ⟨d,k,b,fun t a => ?_⟩
    obtain ⟨x,i,v⟩ := touches.mp a
    obtain ⟨l,o⟩ := ((plan t).cover x).mp v
    exact u t l ⟨x,i,o⟩
  have total : (touched R H).card ≤ (oldPairs G H).card + ∑ t : Row G L, price G t.val := by
    rw [show touched R H = univ.filter (fun e => Live (R e) H) by
      ext e;rw [touches,mem_filter];exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩]
    rw [card_filter,Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have k := sum_le_sum (s := univ) fun e _ => bound e
    conv_rhs at k => rw [Fintype.sum_sum_type]
    simpa only [R,H,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,
      mul_one,add_comm] using k
  have := outside_balance m ls
  have := old_count G H
  unfold H at *
  omega

noncomputable def charge (G : SimpleGraph V) (D : Finset V) : ℕ :=
  if FourTree G D then D.card else 4 * D.card - 8

theorem mixed_count (m : Core G S) (big : 5 < S.card) (ls : L ⊆ lo G S)
    (large : 3 ≤ (S \ L).card)
    (parts : ∀ D, Component G L D → FourTree G D ∨ Wide G (S \ L) D) :
    (∑ t : Row G L, charge G t.val) + 4 ≤ 2 * (hi G S).card := by
  have t := mixed_toll m big ls large parts
  have each (D) (d : Component G L D) :
      charge G D + 4 * price G D ≤ 2 * crossing G D (S \ L) := by
    by_cases tree : FourTree G D
    · simpa [charge,price,tree] using four_exits ls d tree
    have reg := ((parts D d).resolve_left tree).1
    have k (i) (a : i ∈ D) : degIn G (S \ L) i = 2 := by
      have q := degrees ls i
      rw [← d.degree a,reg i a,(mem_filter.mp (ls (d.sub a))).2] at q
      omega
    obtain ⟨v,l⟩ := d.nonempty
    have h := degIn_card (G := G) l
    rw [reg _ l] at h
    rw [crossing_comm,crossing,sum_congr rfl k,sum_const,smul_eq_mul]
    simp only [charge,price,ite_eq_right tree]
    omega
  have u : (∑ d : Row G L, crossing G d.val (S \ L)) ≤ crossing G L (S \ L) := by
    unfold crossing
    rw [sum_comm]
    exact sum_le_sum fun x _ => contact_sum x
  have k := sum_le_sum (s := univ) (fun t : Row G L => fun _ => each _ t.property)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at k
  omega

end ThreeEdges.Slots

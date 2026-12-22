import Reverse.Menu

/-! Core members of a six-clique. At most one member is a tip. -/
open Finset
namespace BK9.Reverse
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {Q R K P D : Finset V} {x y z : V} {X : Finset (Finset V)}

noncomputable def core (G : SimpleGraph V) (Q : Finset V) : Finset V := by
  classical
  exact Q.filter fun x => ∀ R, G.IsNClique 6 R → Hit R Q → x ∈ R

omit [DecidableEq V] in
theorem in_core : x ∈ core G Q ↔ x ∈ Q ∧ ∀ R, G.IsNClique 6 R → Hit R Q → x ∈ R := by
  classical
  exact mem_filter

omit [DecidableEq V] in
theorem core_sub (G : SimpleGraph V) (Q : Finset V) : core G Q ⊆ Q :=
  fun _ h => (in_core.mp h).1

theorem Overlap.rest (ov : Overlap G) (c : G.IsNClique 6 Q)
    (b : G.IsNClique 6 R) (h : Hit R Q) (hx : x ∈ Q) (n : x ∉ R) :
    Q.erase x ⊆ R := by
  have e := ov _ _ b c h
  have u : R ∩ Q ⊆ Q.erase x := by
    intro v hv
    exact mem_erase.mpr ⟨by rintro rfl; exact n (mem_inter.mp hv).1,(mem_inter.mp hv).2⟩
  have a := eq_of_subset_of_card_le u (by rw [card_erase_of_mem hx,c.card_eq]; exact e)
  exact a ▸ inter_subset_left

theorem Overlap.tip (ov : Overlap G) (f : G.CliqueFree 7)
    (c : G.IsNClique 6 Q) : (Q \ core G Q).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xq,n⟩ := mem_sdiff.mp hx
  obtain ⟨yq,m⟩ := mem_sdiff.mp hy
  simp only [in_core,xq,yq,true_and] at n m
  push Not at n m
  obtain ⟨R,r,h,xr⟩ := n
  obtain ⟨K,k,g,yk⟩ := m
  by_contra ne
  have a := ov.rest c r h xq xr
  have b := ov.rest c k g yq yk
  have e := ov _ _ r k (ov.parts _ _ _ r c k h (fun e => g e.symm))
  have sub : R ∩ K ⊆ (Q.erase x).erase y := by
    intro t ht
    obtain ⟨tr,tk⟩ := mem_inter.mp ht
    refine mem_erase.mpr ⟨by rintro rfl; contradiction,mem_erase.mpr
      ⟨by rintro rfl; contradiction,?_⟩⟩
    by_contra tq
    refine f (insert t Q) (c.insert fun u hu => ?_)
    have tu : t ≠ u := by rintro rfl; contradiction
    by_cases ux : u = x
    · subst u
      exact k.isClique tk (b (mem_erase.mpr ⟨ne,xq⟩)) tu
    exact r.isClique tr (a (mem_erase.mpr ⟨ux,hu⟩)) tu
  have d := e.trans (card_le_card sub)
  rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,yq⟩),card_erase_of_mem xq,c.card_eq] at d
  contradiction

theorem Overlap.core_count (ov : Overlap G) (f : G.CliqueFree 7)
    (c : G.IsNClique 6 Q) : 5 ≤ (core G Q).card := by
  have := ov.tip f c
  have := card_sdiff_add_card_eq_card (core_sub G Q)
  have := c.card_eq
  omega

def Ambiguous (G : SimpleGraph V) (P : Finset V) : Prop :=
  ∃ Q R, G.IsNClique 6 Q ∧ G.IsNClique 6 R ∧ Q ≠ R ∧ P ⊆ Q ∧ P ⊆ R

theorem Overlap.unique (ov : Overlap G) (c : G.IsNClique 6 Q) (hx : x ∈ Q) :
    ¬ Ambiguous G (Q.erase x) ↔ x ∈ core G Q := by
  have t : ∀ R, G.IsNClique 6 R → Q.erase x ⊆ R → x ∈ core G Q → Q = R := by
    intro R r s a
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (Q.erase x).card by
      rw [card_erase_of_mem hx,c.card_eq]; decide)
    have b := (in_core.mp a).2 R r (fun e => disjoint_left.mp e (s hv) (mem_erase.mp hv).2)
    have u := insert_subset b s
    rw [insert_erase hx] at u
    exact eq_of_subset_of_card_le u (by rw [c.card_eq,r.card_eq])
  constructor
  · intro h
    refine in_core.mpr ⟨hx,fun R r hr => ?_⟩
    by_contra n
    exact h ⟨Q,R,c,r,by rintro rfl; contradiction,erase_subset ..,ov.rest c r hr hx n⟩
  · rintro a ⟨R,K,r,k,ne,s,u⟩
    exact ne ((t R r s a).symm.trans (t K k u a))

theorem Node.seen (ov : Overlap G) [DecidableRel G.Adj] (n : Node G D P)
    (c : G.IsNClique 6 Q) (h : Hit P Q) (hx : x ∈ Q) (hn : x ∉ D) :
    4 ≤ degIn G P x := by
  obtain ⟨s,b,K,k,t,_⟩ := n
  have u := ov K Q k c (fun e => h (e.mono_left t))
  have v := card_le_card (union_subset t (inter_subset_left (s₂ := Q)))
  rw [k.card_eq] at v
  have w := card_union_add_card_inter P (K ∩ Q)
  rw [b.card_eq] at w
  refine le_trans (show 4 ≤ (P ∩ (K ∩ Q)).card by omega) (card_le_card ?_)
  intro y hy
  obtain ⟨p,m⟩ := mem_inter.mp hy
  exact mem_anchors.mpr ⟨p,c.isClique hx (mem_inter.mp m).2
    (by rintro rfl; exact hn (s p))⟩

end BK9.Reverse

import CopyInput

/-! # XI §1. A low component containing all ordinary rows, and at most one other group -/

namespace BK9.V3.Static
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S Q C A : Finset V} {P : Finset (Finset V)} {x y v u : V}

namespace Main
variable (m : Main G S P C)
include m

theorem end_contacts : ∃ v ∈ C, ∃ x ∈ highs G S, ∃ a ∈ highs G S,
    x ∈ group P v ∧ (group P x).card = 2 ∧ a ∉ sevenHighs G S P ∧
    (exterior G P).Adj v a := by
  obtain ⟨v,hv,k,zero⟩ := m.leaf
  obtain ⟨lo,two⟩ := mem_filter.mp k
  obtain ⟨q,vq⟩ := m.on_group (mem_sdiff.mpr ⟨(mem_filter.mp lo).1,small_not_free k⟩)
  obtain ⟨x,xq,hi⟩ := m.contains _ q
  have none : v ∉ eightLows G S P := by
    intro h
    have := (mem_filter.mp h).2
    omega
  rw [extra,ite_eq_right none,Nat.sub_zero] at zero
  have enough : (sevenHighs G S P).card < (anchors (exterior G P) (highs G S) v).card := by
    change _ < receipts G S P v
    have := m.budget
    have := m.low_charge lo
    omega
  obtain ⟨a,ha,no⟩ := exists_mem_notMem_of_card_lt_card enough
  exact ⟨v,hv,x,hi,a,(mem_anchors.mp ha).1,xq,by rw [m.group_eq q xq,two],no,
    (mem_anchors.mp ha).2⟩

theorem outside_row (lo : v ∈ lowPart G 4 S) (miss : v ∉ C) :
    group P v ∈ P ∧ v ∈ group P v ∧
    ((group P v).card = 3 ∨ (group P v).card = 4) ∧ 1 ≤ receipts G S P v := by
  obtain ⟨zero,nos,ng⟩ := m.zero_outside lo miss
  obtain ⟨q,vq⟩ := m.on_group (mem_sdiff.mpr ⟨(mem_filter.mp lo).1,ng⟩)
  have two : (group P v).card ≠ 2 := fun eq => nos (mem_filter.mpr ⟨lo,eq⟩)
  have := (toCliques m.toStatic).low_group_size lo q vq
  have := m.low_charge lo
  unfold extra at zero
  exact ⟨q,vq,by omega,by split at zero <;> omega⟩

theorem same_outside (lo : v ∈ lowPart G 4 S) (miss : v ∉ C) (hu : u ∈ lowPart G 4 S)
    (no : u ∉ C) : group P v = group P u := by
  obtain ⟨q,_,a,_⟩ := m.outside_row lo miss
  obtain ⟨r,_,b,_⟩ := m.outside_row hu no
  have bound := m.budget.2.2
  obtain ⟨x,xq,xh⟩ := m.contains _ q
  obtain ⟨y,yr,yh⟩ := m.contains _ r
  have le (v) (hv : v ∈ sevenHighs G S P) : 1 ≤ (sevenHighs G S P).card :=
    card_pos.mpr ⟨v,hv⟩
  have ge (v) (hv : v ∈ eightLows G S P) : 1 ≤ (eightLows G S P).card :=
    card_pos.mpr ⟨v,hv⟩
  have sx (k : (group P v).card = 3) : x ∈ sevenHighs G S P :=
    mem_filter.mpr ⟨xh,by rw [m.group_eq q xq,k]⟩
  have sy (k : (group P u).card = 3) : y ∈ sevenHighs G S P :=
    mem_filter.mpr ⟨yh,by rw [m.group_eq r yr,k]⟩
  have cv (k : (group P v).card = 4) : v ∈ eightLows G S P := mem_filter.mpr ⟨lo,k⟩
  have cu (k : (group P u).card = 4) : u ∈ eightLows G S P := mem_filter.mpr ⟨hu,k⟩
  rcases a with a | a <;> rcases b with b | b
  · have xy := card_le_one.mp (by omega : (sevenHighs G S P).card ≤ 1) x (sx a) y (sy b)
    exact (m.group_eq q xq).symm.trans ((congrArg (group P) xy).trans (m.group_eq r yr))
  · have := le x (sx a)
    have := ge u (cu b)
    omega
  · have := le y (sy b)
    have := ge v (cv a)
    omega
  exact congrArg (group P)
    (card_le_one.mp (by omega : (eightLows G S P).card ≤ 1) v (cv a) u (cu b))

theorem spare (lo : v ∈ lowPart G 4 S) (miss : v ∉ C)
    (two : (group P x).card = 2) (notseven : y ∉ sevenHighs G S P) :
    ∃ b ∈ group P v, b ∈ highs G S ∧ b ≠ x ∧ b ≠ y := by
  obtain ⟨q,vq,size,_⟩ := m.outside_row lo miss
  have exists' : ∃ b ∈ group P v, b ∈ highs G S ∧ b ≠ y := by
    rcases size with k | k
    · obtain ⟨b,bq,hi⟩ := m.contains _ q
      have h : b ∈ sevenHighs G S P := mem_filter.mpr ⟨hi,by rw [m.group_eq q bq,k]⟩
      exact ⟨b,bq,hi,fun eq => notseven (eq ▸ h)⟩
    have few := m.budget.2.2
    have less : ({v,y} : Finset V).card < (group P v).card := by
      have := card_insert_le v {y}
      rw [card_singleton] at this
      omega
    obtain ⟨b,bq,other⟩ := exists_mem_notMem_of_card_lt_card less
    simp only [mem_insert,mem_singleton,not_or] at other
    refine ⟨b,bq,(m.high_or_low (m.support _ q bq)).resolve_right ?_,other.2⟩
    intro bl
    exact other.1 (card_le_one.mp (by omega : (eightLows G S P).card ≤ 1) b
      (mem_filter.mpr ⟨bl,by rw [m.group_eq q bq,k]⟩) v (mem_filter.mpr ⟨lo,k⟩))
  obtain ⟨b,bq,bh,ne⟩ := exists'
  refine ⟨b,bq,bh,?_,ne⟩
  intro eq
  rw [← eq,m.group_eq q bq] at two
  omega

theorem impossible : False := by
  obtain ⟨v,hv,x,xh,a,ah,xq,two,notseven,edge⟩ := m.end_contacts
  have vx := m.group_eq (m.group_mem xh) (same_group.mp xq)
  have apart : group P x ≠ group P a :=
    fun eq => edge.2 ((vx.trans eq).symm ▸ m.high_self ah)
  obtain ⟨c,col,same⟩ := m.prescribe_pair xh ah apart
  have reach (u) (hu : u ∈ C) : Reach G (lowPart G 4 S) u v :=
    Reach.mono (exterior_connected m.comp.conn u hu v hv) m.comp.sub
  by_cases all : lowPart G 4 S ⊆ C
  · exact m.repeat_finish col (fun u hu =>
      ⟨v,m.comp.sub hv,m.copies (m.comp.sub hv) xh xq ah edge same,reach u (all hu)⟩)
  obtain ⟨z,lo,miss⟩ := not_subset.mp all
  obtain ⟨q,zq,_,pos⟩ := m.outside_row lo miss
  obtain ⟨b,bq,bh,bx,ba⟩ := m.spare lo miss two notseven
  obtain ⟨y,hy,adj⟩ := degIn_pos_iff.mp pos
  obtain ⟨d,cd,keep,rep⟩ := m.copy_input col lo bh bq hy adj
  have same' : d x = d a := by rw [keep _ bx.symm,keep _ ba.symm,same]
  apply m.repeat_finish cd
  intro u hu
  by_cases k : u ∈ C
  · exact ⟨v,m.comp.sub hv,m.copies (m.comp.sub hv) xh xq ah edge same',reach u k⟩
  refine ⟨z,lo,rep,?_⟩
  by_cases eq : u = z
  · subst u;exact .refl
  have uq := (m.outside_row hu k).2.1
  rw [m.same_outside hu k lo miss] at uq
  exact .single ⟨m.clique _ q u uq z zq eq,lo⟩

end Main

theorem no_small (m : Static G S P) (pos : 0 < (smallHighs G S P).card) : False := by
  have small : Small G S P := ⟨m,pos⟩
  obtain ⟨u,hu⟩ := small.free_exists
  obtain ⟨C,p,uc⟩ := component_exists (exterior G P) (m.ungrouped_low hu)
  exact Main.impossible ⟨small,p,⟨u,mem_inter.mpr ⟨uc,hu⟩⟩⟩

end BK9.V3.Static

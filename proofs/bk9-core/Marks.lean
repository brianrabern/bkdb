import Pressure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Fork.Board
open Finset Function
open scoped Classical

variable {V Q : Type*} (B : Board V Q)
  (L R : V → C → Prop) (f g : V → C)

/-- A unique veto of an otherwise common color at a disagreement. -/
def Sole (q : Q) (u : V) (a : C) :=
  f u ≠ g u ∧ L u a ∧ R u a ∧ (B.clique q).Veto f u a ∧
  (∀ p, p ≠ q → ¬ (B.clique p).Veto f u a) ∧ (∀ p, ¬ (B.clique p).Veto g u a)

/-- One mark for each supporting row at a free port. -/
def Mark (q : Q) (v : V) :=
  ∃ i j k b u, (B.clique q).Pair f i j (f v) b ∧
    k ≠ i ∧ k ≠ j ∧ v ∈ (B.clique q).rows k ∧
    u ∈ (B.clique q).rows i ∧ B.Sole L R f g q u (f v)

def Budget := ∀ v, ∀ I : Finset Q, (∀ p ∈ I, B.Touch p v) →
  I.card ≤ (univ.filter (L v)).card

variable {B L R f g} {q r : Q} {v : V}

theorem Mark.free (m : B.Mark L R f g q v) (ok : B.Legal L f) :
    B.Touch q v ∧ B.Rich f q ∧ ∀ z, ¬ (B.clique q).Veto f v z := by
  obtain ⟨i,j,k,b,u,p,ki,kj,mv,_⟩ := m
  refine ⟨⟨k,mv⟩,⟨i,j,_,b,p⟩,?_⟩
  rintro z ⟨l,ml,pin⟩
  rw [(B.clique q).unique ml mv] at pin
  obtain ⟨π,d,h⟩ := ok.2 q
  have kz := pin π d h
  obtain ⟨w,_,n⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert (π k) {f v,b} : Finset C).card < (univ : Finset C).card by
      rw [card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1))
        (by decide))
  simp only [mem_insert,mem_singleton,not_or] at n
  obtain ⟨ρ,s,y,e⟩ := p.arrange (ok.2 q) ki kj n.2.1 n.2.2
  exact n.1 (e.symm.trans ((pin ρ s y).trans kz.symm))

/-- Two marks on a differing row require a second clique shared with
a row whose sole veto is being supported. That clique has at most one
fixed port. -/
theorem crossing [Fintype Q] (cl : B.Stable L R f g) (budget : B.Budget L)
    (diff : f v ≠ g v) (m : B.Mark L R f g q v) (n : B.Mark L R f g r v) (qr : q ≠ r) :
    ∃ p u, p ≠ q ∧ v ≠ u ∧ B.Touch p v ∧ B.Touch p u ∧ B.Touch q v ∧
      B.Touch q u ∧ ¬ B.Rich f p := by
  classical
  obtain ⟨x,_,fq⟩ := m.free cl.1
  obtain ⟨y,_,fr⟩ := n.free cl.1
  obtain ⟨t,lt,ne,free⟩ := opportunity cl.1 v (budget v) qr x y fq fr
  obtain ⟨i,j,k,b,u,p,ki,kj,mv,mu,du,lc,rc,_,first,second⟩ := m
  have vu : v ≠ u := by rintro rfl; exact ki ((B.clique q).unique mv mu)
  by_contra! no
  have rich := fun z (e : z ≠ q) (a : B.Touch z v) (d : B.Touch z u) =>
    no z u e vu a d x ⟨i,mu⟩
  rcases cl.redundant diff rich lt ne free p ki kj mv mu du lc rc with ⟨z,e,h⟩|⟨z,h⟩
  · exact first z e h
  exact second z h

variable [Fintype V]

noncomputable def votes (B : Board V Q) (f : V → C) (q : Q) :=
  univ.filter fun z : V × C => (B.clique q).Veto f z.1 z.2

noncomputable def singles (B : Board V Q) (L R : V → C → Prop) (f g : V → C) (q : Q) :=
  univ.filter fun z : V × C => B.Sole L R f g q z.1 z.2

noncomputable def marked (B : Board V Q) (L R : V → C → Prop) (f g : V → C) (q : Q) :=
  univ.filter (B.Mark L R f g q)

theorem solo_sub (B : Board V Q) (L R : V → C → Prop) (f g : V → C) (q : Q) :
    B.singles L R f g q ⊆ B.votes f q := fun _ m =>
  mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.2.2.2.1⟩

theorem two (ok : B.Legal L f) (q : Q) (a : C) :
    #((B.votes f q).filter fun z => z.2 = a) ≤ 2 := by
  by_cases seen : ∃ i, (B.clique q).Pins f i a
  · obtain ⟨i,h⟩ := seen
    obtain ⟨π,d,y⟩ := ok.2 q
    have inc : ((B.votes f q).filter fun z => z.2 = a) ⊆
        ((B.clique q).rows i).image (fun w => (w,a)) := by
      rintro ⟨v,c⟩ m
      obtain ⟨m,e⟩ := mem_filter.mp m
      change c = a at e
      subst c
      obtain ⟨k,mv,p⟩ := (mem_filter.mp m).2
      have eq := d ((p π d y).trans (h π d y).symm)
      exact mem_image.mpr ⟨v,eq ▸ mv,rfl⟩
    exact (card_le_card inc).trans (card_image_le.trans ((B.clique q).cap i))
  apply le_trans (b := 0) _ (by decide)
  rw [nonpos_iff_eq_zero,card_eq_zero,eq_empty_iff_forall_notMem]
  intro z m
  obtain ⟨m,e⟩ := mem_filter.mp m
  obtain ⟨k,_,p⟩ := (mem_filter.mp m).2
  exact seen ⟨k,e ▸ p⟩

theorem capacity (ok : B.Legal L f) (q : Q) :
    #(B.votes f q) ≤ 4 ∧ (¬ B.Rich f q → #(B.votes f q) ≤ 2) := by
  let I := univ.filter fun i => ∃ a, (B.clique q).Pins f i a
  obtain ⟨π,d,h⟩ := ok.2 q
  obtain ⟨W,w,_,mob⟩ := Clique.flexible d h
  have inc : I ⊆ univ \ W := by
    intro k m
    obtain ⟨a,p⟩ := (mem_filter.mp m).2
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro mk
    obtain ⟨ρ,s,y,n⟩ := mob k mk
    exact n ((p ρ s y).trans (p π d h).symm)
  have le := card_le_card inc
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at le
  have sub : B.votes f q ⊆ I.biUnion (fun i =>
      ((B.clique q).rows i).image (fun v => (v,π i))) := by
    rintro ⟨v,c⟩ m
    obtain ⟨i,mv,p⟩ := (mem_filter.mp m).2
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,c,p⟩,mem_image.mpr
      ⟨v,mv,Prod.ext rfl (p π d h)⟩⟩
  have bd := ((card_le_card sub).trans card_biUnion_le).trans
    (sum_le_card_nsmul _ _ 2 (fun i _ => card_image_le.trans ((B.clique q).cap i)))
  change #(B.votes f q) ≤ I.card * 2 at bd
  refine ⟨by omega,fun no => ?_⟩
  have small : I.card ≤ 1 := by
    by_contra! high
    obtain ⟨i,mi,j,mj,ne⟩ := one_lt_card.mp high
    obtain ⟨a,p⟩ := (mem_filter.mp mi).2
    obtain ⟨b,r⟩ := (mem_filter.mp mj).2
    exact no ⟨i,j,a,b,Clique.pair (ok.2 q) ne p r⟩
  omega

theorem weight (ok : B.Legal L f) (R : V → C → Prop) (g : V → C) (q : Q) :
    #(B.votes f q) + #(B.singles L R f g q) ≤ 4 + #(B.marked L R f g q) := by
  have bd := capacity ok q
  by_cases rich : B.Rich f q
  · apply Nat.add_le_add bd.1
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => mem_univ _),
        card_eq_sum_card_fiberwise (s := B.marked L R f g q) (f := f) (t := univ)
          (fun _ _ => mem_univ _)]
    apply sum_le_sum
    intro c _
    by_cases nz : ((B.singles L R f g q).filter fun z => z.2 = c).Nonempty
    · obtain ⟨⟨u,d⟩,m⟩ := nz
      obtain ⟨m,e⟩ := mem_filter.mp m
      change d = c at e
      subst d
      have sole : B.Sole L R f g q u c := (mem_filter.mp m).2
      obtain ⟨i,mu,pin⟩ := sole.2.2.2.1
      obtain ⟨l,j,a,b,p⟩ := rich
      obtain ⟨j',b',pair⟩ : ∃ j' b', (B.clique q).Pair f i j' c b' := by
        by_cases il : i = l
        · subst l; exact ⟨j,b,Clique.pair (ok.2 q) p.ne pin p.right⟩
        exact ⟨l,a,Clique.pair (ok.2 q) il pin p.left⟩
      have many : 1 < (univ \ ({i,j'} : Finset C)).card := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair pair.ne]
        decide
      let S := (B.marked L R f g q).filter fun v => f v = c
      have witness (k) (mk : k ∈ univ \ ({i,j'} : Finset C)) :
          ∃ v ∈ S, v ∈ (B.clique q).rows k := by
        simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at mk
        obtain ⟨v,mv,e⟩ := mem_image.mp (show c ∈ ((B.clique q).rows k).image f by
          rw [pair.rest k mk.2.1 mk.2.2]; simp)
        exact ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,i,j',k,b',u,
          e.symm ▸ pair,mk.2.1,mk.2.2,mv,mu,e.symm ▸ sole⟩,e⟩,mv⟩
      obtain ⟨k,mk,t,mt,ne⟩ := one_lt_card.mp many
      obtain ⟨v,mv,x⟩ := witness k mk
      obtain ⟨w,mw,y⟩ := witness t mt
      have low : 1 < S.card := one_lt_card.mpr
        ⟨v,mv,w,mw,by rintro rfl; exact ne ((B.clique q).unique x y)⟩
      exact ((card_le_card (filter_subset_filter _ (B.solo_sub L R f g q))).trans
        (two ok q c)).trans low
    rw [not_nonempty_iff_eq_empty.mp nz,card_empty]; exact Nat.zero_le _
  have := bd.2 rich
  have := card_le_card (B.solo_sub L R f g q)
  omega

variable [Fintype Q]

noncomputable def need (L R : V → C → Prop) (f g : V → C) :=
  univ.filter fun z : V × C => f z.1 ≠ g z.1 ∧ L z.1 z.2 ∧ R z.1 z.2

noncomputable def count (F : Q → Finset (V × C)) (z : V × C) :=
  #(univ.filter fun p => z ∈ F p)

theorem transpose {U : Type*} [Fintype U] (F : Q → Finset U) :
    ∑ q, #(F q) = ∑ z, #(univ.filter fun p => z ∈ F p) := by
  simp_rw [card_filter]
  rw [sum_comm (s := (univ : Finset U))]
  apply sum_congr rfl
  intro p _
  rw [← card_filter]
  congr 1
  ext; simp

theorem counted (B : Board V Q) (f : V → C) (z : V × C) (q : Q)
    (hit : (B.clique q).Veto f z.1 z.2) :
    1 ≤ count (B.votes f) z :=
  card_pos.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hit⟩⟩⟩

theorem alone (B : Board V Q) (L R : V → C → Prop) (f g : V → C) (z : V × C)
    (h : f z.1 ≠ g z.1 ∧ L z.1 z.2 ∧ R z.1 z.2) (hit : ∃ q, (B.clique q).Veto f z.1 z.2) :
    2 ≤ count (B.votes f) z + count (B.singles L R f g) z + count (B.votes g) z := by
  obtain ⟨p,hp⟩ := hit
  have one := B.counted f z p hp
  by_cases other : ∃ r, (B.clique r).Veto g z.1 z.2
  · obtain ⟨r,hr⟩ := other
    have := B.counted g z r hr
    omega
  by_cases again : ∃ r, r ≠ p ∧ (B.clique r).Veto f z.1 z.2
  · obtain ⟨r,ne,hr⟩ := again
    have : 1 < count (B.votes f) z := one_lt_card.mpr
      ⟨r,by simp [votes,hr],p,by simp [votes,hp],ne⟩
    omega
  push Not at other again
  have sole : B.Sole L R f g p z.1 z.2 := ⟨h.1,h.2.1,h.2.2,hp,again,other⟩
  have : 0 < count (B.singles L R f g) z := card_pos.mpr ⟨p,by simp [singles,sole]⟩
  omega

noncomputable def mass (B : Board V Q) (L R : V → C → Prop) (f g : V → C) :=
  ∑ q, (#(B.votes f q) + #(B.singles L R f g q))

theorem demand (cl : B.Stable L R f g) :
    #(need L R f g) * 2 ≤ B.mass L R f g + B.mass R L g f := by
  unfold mass
  rw [← sum_const_nat (s := need L R f g) (f := fun _ => 2) (by intros; rfl)]
  simp only [sum_add_distrib,transpose (B.votes f),transpose (B.votes g),
    transpose (B.singles L R f g),transpose (B.singles R L g f)]
  simp only [← sum_add_distrib]
  apply le_trans _ (sum_le_sum_of_subset (subset_univ (need L R f g)))
  apply sum_le_sum
  intro z mz
  obtain ⟨ne,l,r⟩ := (mem_filter.mp mz).2
  have co (F : Q → Finset (V × C)) [d : DecidablePred fun p => z ∈ F p] :
      #(univ.filter (fun p => z ∈ F p)) = count F z := by
    unfold count
    congr 1; ext; simp
  simp only [co]
  rcases cl.cover ne l r with h|h
  · have := B.alone L R f g z ⟨ne,l,r⟩ h
    omega
  have := B.alone R L g f z ⟨ne.symm,r,l⟩ h
  omega

noncomputable def thin (B : Board V Q) (f : V → C) :=
  univ.filter fun q => ¬ B.Rich f q

noncomputable def agree (f g : V → C) := univ.filter fun v => f v = g v

theorem capMass (ok : B.Legal L f) (R : V → C → Prop) (g : V → C) :
    B.mass L R f g + 4 * #(B.thin f) ≤ 8 * Fintype.card Q := by
  have h (q) : #(B.votes f q) + #(B.singles L R f g q) +
      (if ¬ B.Rich f q then 4 else 0) ≤ 8 := by
    have := card_le_card (B.solo_sub L R f g q)
    obtain ⟨bd,more⟩ := capacity ok q
    split <;> grind
  have le := sum_le_sum (s := univ) (fun q _ => h q)
  rw [sum_add_distrib,← sum_filter, sum_const_nat (f := fun _ : Q => 4) (m := 4) (by intros; rfl),
    sum_const_nat (f := fun _ : Q => 8) (m := 8) (by intros; rfl),card_univ] at le
  rwa [Nat.mul_comm 4,Nat.mul_comm 8]

omit [Fintype V] in
theorem budget4 (budget : B.Budget L) (v : V) :
    #(univ.filter fun p => B.Touch p v) ≤ 4 := by
  apply (budget v _ (fun p m => (mem_filter.mp m).2)).trans
  simpa using card_le_card (filter_subset (L v) univ)

noncomputable def sparseRows (B : Board V Q) (f : V → C) (q : Q) :=
  univ.filter fun v => B.Touch q v ∧ ¬ B.Rich f q

theorem sparseSum (B : Board V Q) (f : V → C) :
    ∑ q, #(B.sparseRows f q) ≤ 8 * #(B.thin f) := by
  have h (q) : #(B.sparseRows f q) ≤ if ¬ B.Rich f q then 8 else 0 := by
    split
    · have sub : B.sparseRows f q ⊆ univ.biUnion (B.clique q).rows := by
        intro v mv
        obtain ⟨i,mi⟩ := (mem_filter.mp mv).2.1
        exact mem_biUnion.mpr ⟨i,mem_univ _,mi⟩
      apply ((card_le_card sub).trans card_biUnion_le).trans
      simpa using sum_le_card_nsmul univ (fun i => #((B.clique q).rows i)) 2
        (fun i _ => (B.clique q).cap i)
    · rename_i n
      simp [sparseRows,not_not.mp n]
  have le := sum_le_sum (s := univ) (fun q _ => h q)
  rw [← sum_filter, sum_const_nat (f := fun _ : Q => 8) (m := 8) (by intros; rfl)] at le
  rwa [Nat.mul_comm]

def Linear (B : Board V Q) := ∀ p q v u, p ≠ q → v ≠ u →
  B.Touch p v → B.Touch p u → B.Touch q v → B.Touch q u → False

theorem rowBound (cl : B.Stable L R f g) (budget : B.Budget L) (v : V)
    (e : ℕ) (mode : B.Linear ∨ e = 2) :
    #(univ.filter fun p => v ∈ B.marked L R f g p) ≤
      1 + (if f v = g v then 3 else 0) + e * #(univ.filter fun p => v ∈ B.sparseRows f p) := by
  let M := univ.filter fun p => v ∈ B.marked L R f g p
  let I := univ.filter fun p => B.Touch p v
  have get (p) (m : p ∈ M) : B.Mark L R f g p v := (mem_filter.mp (mem_filter.mp m).2).2
  have sub : M ⊆ I := fun p m => mem_filter.mpr ⟨mem_univ _,((get p m).free cl.1).1⟩
  have bd : I.card ≤ 4 := budget4 budget v
  by_cases eq : f v = g v
  · rw [ite_eq_left eq]
    exact (card_le_card sub).trans (bd.trans (Nat.le_add_right 4 _))
  by_cases few : M.card ≤ 1
  · exact few.trans (by omega)
  obtain ⟨q,mq,r,mr,ne⟩ := one_lt_card.mp (not_le.mp few)
  obtain ⟨p,u,pq,vu,y,z,h,k,t⟩ := crossing cl budget eq (get q mq) (get r mr) ne
  rcases mode with lin|rfl
  · exact (lin p q v u pq vu y z h k).elim
  have small : M.card < I.card := card_lt_card ⟨sub,fun other =>
    t ((get p (other (mem_filter.mpr ⟨mem_univ _,y⟩))).free cl.1).2.1⟩
  have pos : 0 < #(univ.filter fun q => v ∈ B.sparseRows f q) :=
    card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,y,t⟩⟩⟩
  exact (show M.card ≤ 3 by omega).trans (by omega)

theorem markedMass (cl : B.Stable L R f g) (budget : B.Budget L)
    (e : ℕ) (mode : B.Linear ∨ e = 2) :
    B.mass L R f g ≤ Fintype.card Q * 4 + Fintype.card V + #(agree f g) * 3 +
      e * (8 * #(B.thin f)) := by
  have bd := sum_le_sum (s := univ) (fun q _ => weight cl.1 R g q)
  rw [sum_add_distrib (f := fun _ => 4),sum_const_nat (f := fun _ : Q => 4)
    (m := 4) (by intros; rfl),card_univ,transpose (B.marked L R f g)] at bd
  have le := sum_le_sum (s := univ) (fun v _ => rowBound cl budget v e mode)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← mul_sum,
    ← transpose (B.sparseRows f),sum_const_nat (f := fun _ : V => 1) (m := 1)
    (by intros; rfl),sum_const_nat (f := fun _ : V => 3) (m := 3)
    (by intros; rfl),card_univ,mul_one] at le
  have last := Nat.mul_le_mul_left e (B.sparseSum f)
  unfold mass agree
  omega

/-- Removing one fully occupied clique from n = 2(m+1) lows leaves
at most eight forbidden (row,color) pairs across both lists. -/
theorem needed (L R : V → C → Prop) (f g : V → C)
    (cost : #(univ.filter fun z : V × C => ¬ (L z.1 z.2 ∧ R z.1 z.2)) ≤ 8) :
    Fintype.card V * 4 ≤ #(need L R f g) + #(agree f g) * 4 + 8 := by
  let U := univ.filter fun z : V × C => ¬ (L z.1 z.2 ∧ R z.1 z.2)
  have sub : (univ : Finset (V × C)) ⊆ (need L R f g ∪ (agree f g ×ˢ univ)) ∪ U := by
    intro z _
    by_cases h : f z.1 = g z.1
    · simp [agree,h]
    by_cases m : L z.1 z.2 ∧ R z.1 z.2
    · simp [need,h,m.1,m.2]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,m⟩)
  have le := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le _ _) cost)
  simpa [Fintype.card_prod] using le

/-- Even stability under edits on two rows forces the pair to agree on a positive fraction of all rows. -/
theorem agreement (cl : B.Stable L R f g) (l : B.Budget L) (r : B.Budget R)
    (size : Fintype.card V = 2 * (Fintype.card Q + 1))
    (cost : #(univ.filter fun z : V × C => ¬ (L z.1 z.2 ∧ R z.1 z.2)) ≤ 8) :
    Fintype.card V ≤ 23 * #(agree f g) + 4 ∧
    (B.Linear → Fintype.card V ≤ 7 * #(agree f g) + 4) := by
  have eq : agree g f = agree f g := by ext; simp [agree,eq_comm]
  have n := needed L R f g cost
  have d := demand cl
  have ca := capMass cl.1 R g
  have cb := capMass cl.2.1 L f
  constructor
  · have a := markedMass cl l 2 (.inr rfl)
    have b := markedMass cl.flip r 2 (.inr rfl)
    rw [eq] at b
    omega
  intro lin
  have a := markedMass cl l 0 (.inl lin)
  have b := markedMass cl.flip r 0 (.inl lin)
  rw [eq] at b
  omega

/-- If the agreement bound fails, we can find the improvement by
trying pairs of differing rows and their four colors. -/
theorem improve (a : B.Legal L f) (b : B.Legal R g) (l : B.Budget L) (r : B.Budget R)
    (size : Fintype.card V = 2 * (Fintype.card Q + 1))
    (cost : #(univ.filter fun z : V × C => ¬ (L z.1 z.2 ∧ R z.1 z.2)) ≤ 8)
    (few : 23 * #(agree f g) + 4 < Fintype.card V ∨
      (B.Linear ∧ 7 * #(agree f g) + 4 < Fintype.card V)) :
    ∃ u v, f u ≠ g u ∧ f v ≠ g v ∧ ∃ h k, B.Legal L h ∧ B.Legal R k ∧
      (∀ w, w ≠ u → w ≠ v → h w = f w ∧ k w = g w) ∧ h u = k u := by
  by_contra! no
  have stable : B.Stable L R f g := ⟨a,b,no⟩
  obtain ⟨gen,lin⟩ := agreement stable l r size cost
  rcases few with h|⟨e,h⟩
  · exact gen.not_gt h
  exact (lin e).not_gt h

end Fork.Board

import Marks

/-! Move one supporting row and settle two disagreements. -/
namespace Fork.Board
open Function Finset
open scoped Classical
variable {V Q : Type*} {B : Board V Q} {L R : V → C → Prop} {f g : V → C}
  {u w v : V} {q r : Q} {a t : C}

/-- Take two rows to the same color. No port of one can differ
from the port of the other in a clique meeting both. -/
def Separate (B : Board V Q) (u w : V) :=
  ∀ p i j, u ∈ (B.clique p).rows i → w ∈ (B.clique p).rows j → i = j

variable [DecidableEq V]
theorem together (ok : B.Legal L f) (sep : B.Separate u w) (lu : L u a) (lw : L w a)
    (fu : ∀ p, ¬ (B.clique p).Veto f u a) (fw : ∀ p, ¬ (B.clique p).Veto f w a) :
    B.Legal L (update (update f u a) w a) := by
  apply (ok.edit lu fu).edit lw
  rintro p ⟨j,mj,pin⟩
  apply fw p
  refine ⟨j,mj,?_⟩
  intro π inj fit
  by_contra no
  apply no
  apply pin π inj
  intro i z mz
  by_cases zu : z = u
  · subst z
    rw [update_self,sep p i j mz mj]
    exact Ne.symm no
  rw [update_of_ne zu]
  exact fit i z mz

/-- A mark with its beneficiary specified. -/
def Helps (B : Board V Q) (L R : V → C → Prop) (f g : V → C) (q : Q) (v u : V) :=
  ∃ i j k b, (B.clique q).Pair f i j (f v) b ∧
    k ≠ i ∧ k ≠ j ∧ v ∈ (B.clique q).rows k ∧
    u ∈ (B.clique q).rows i ∧ B.Sole L R f g q u (f v)

omit [DecidableEq V] in
theorem Helps.data (h : B.Helps L R f g q v u) :
    v ≠ u ∧ B.Touch q v ∧ B.Touch q u ∧ B.Sole L R f g q u (f v) := by
  obtain ⟨i,_,k,_,_,ne,_,mv,mu,s⟩ := h
  exact ⟨by rintro rfl; exact ne ((B.clique q).unique mv mu),⟨k,mv⟩,⟨i,mu⟩,s⟩

omit [DecidableEq V] in
theorem helps (h : B.Mark L R f g q v) : ∃ u, B.Helps L R f g q v u := by
  obtain ⟨i,j,k,b,u,x⟩ := h
  exact ⟨u,i,j,k,b,x⟩

theorem Helps.unlock (h : B.Helps L R f g q v u) (ok : B.Legal L f)
    (other : ∀ p, p ≠ q → B.Touch p v → B.Touch p u → B.Rich f p)
    (ne : t ≠ f v) (free : ∀ p, ¬ (B.clique p).Veto f v t) :
    ∀ p, ¬ (B.clique p).Veto (update f v t) u (f v) := by
  obtain ⟨i,j,k,b,pair,ki,kj,mv,mu,_,_,_,_,first,_⟩ := h
  intro p hit
  by_cases eq : p = q
  · subst p
    obtain ⟨l,m,pin⟩ := hit
    rw [(B.clique q).unique m mu] at pin
    exact pair.release (ok.2 q) ki kj mv ne (Ne.symm ki) pin
  apply first p eq
  by_cases seen : B.Touch p v
  · have hu : B.Touch p u := by obtain ⟨l,m,_⟩ := hit; exact ⟨l,m⟩
    obtain ⟨_,_,_,_,d⟩ := other p eq seen hu
    exact d.no_new (ok.2 p) ne (free p) hit
  obtain ⟨l,m,pin⟩ := hit
  refine ⟨l,m,fun π inj fit => pin π inj ?_⟩
  intro z w mw
  rw [update_of_ne (show w ≠ v by rintro rfl; exact seen ⟨z,mw⟩)]
  exact fit z w mw

/-- Both new agreements have v's old color. Only v can be lost. -/
def Gain (B : Board V Q) (L R : V → C → Prop) (f g : V → C) (v u w : V) :=
  v ≠ u ∧ v ≠ w ∧ u ≠ w ∧ f u ≠ g u ∧ f w ≠ g w ∧
  ∃ h k, B.Legal L h ∧ B.Legal R k ∧ h u = f v ∧ k u = f v ∧ h w = f v ∧ k w = f v ∧
    h v ≠ f v ∧ k v = g v ∧ ∀ z, z ≠ v → z ≠ u → z ≠ w → h z = f z ∧ k z = g z

omit [DecidableEq V] in
theorem trade (left : B.Legal L f) (right : B.Legal R g)
    (x : B.Helps L R f g q v u) (y : B.Helps L R f g r v w)
    (uw : u ≠ w) (sep : B.Separate u w)
    (ox : ∀ p, p ≠ q → B.Touch p v → B.Touch p u → B.Rich f p)
    (oy : ∀ p, p ≠ r → B.Touch p v → B.Touch p w → B.Rich f p)
    (lt : L v t) (ne : t ≠ f v) (free : ∀ p, ¬ (B.clique p).Veto f v t) :
    B.Gain L R f g v u w := by
  obtain ⟨vu,_,_,du,lu,ru,_,_,su⟩ := x.data
  obtain ⟨vw,_,_,dw,lw,rw,_,_,sw⟩ := y.data
  have a := together (left.edit lt free) sep lu lw (x.unlock left ox ne free)
    (y.unlock left oy ne free)
  have b := together right sep ru rw su sw
  refine ⟨vu,vw,uw,du,dw,_,_,a,b,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [uw]
  · simp [uw]
  · simp
  · simp
  · simp [vu,vw,ne]
  · simp [vu,vw]
  intro z zv zu zw
  simp [zv,zu,zw]

omit [DecidableEq V] in
def Short (B : Board V Q) (v : V) : Prop :=
  (∃ q p u, q ≠ p ∧ v ≠ u ∧ B.Touch q v ∧ B.Touch q u ∧ B.Touch p v ∧ B.Touch p u) ∨
  (∃ q r p u w, q ≠ r ∧ p ≠ q ∧ p ≠ r ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w ∧
    B.Touch q v ∧ B.Touch q u ∧ B.Touch r v ∧ B.Touch r w ∧ B.Touch p u ∧ B.Touch p w)

variable [Fintype Q]
omit [DecidableEq V] in
theorem doubleMark (left : B.Legal L f) (right : B.Legal R g) (budget : B.Budget L)
    (m : B.Mark L R f g q v) (n : B.Mark L R f g r v)
    (qr : q ≠ r) (long : ¬ B.Short v) :
    ∃ u w, B.Gain L R f g v u w := by
  obtain ⟨x,_,fq⟩ := m.free left
  obtain ⟨y,_,fr⟩ := n.free left
  obtain ⟨t,lt,ne,free⟩ := opportunity left v (budget v) qr x y fq fr
  obtain ⟨u,h⟩ := helps m
  obtain ⟨w,d⟩ := helps n
  obtain ⟨vu,_,qu,_,_,_,_,sole,_⟩ := h.data
  obtain ⟨vw,_,rw,_,_,_,vote,_⟩ := d.data
  have uw : u ≠ w := by rintro rfl; exact sole r (Ne.symm qr) vote
  refine ⟨u,w,trade left right h d uw ?_ ?_ ?_ lt ne free⟩
  · intro p i j mi mj
    exfalso
    have pu : B.Touch p u := ⟨i,mi⟩
    have pw : B.Touch p w := ⟨j,mj⟩
    by_cases pq : p = q
    · subst p; exact long (.inl ⟨q,r,w,qr,vw,x,pw,y,rw⟩)
    by_cases pr : p = r
    · subst p; exact long (.inl ⟨q,r,u,qr,vu,x,qu,y,pu⟩)
    exact long (.inr ⟨q,r,p,u,w,qr,pq,pr,vu,vw,uw,x,qu,y,rw,pu,pw⟩)
  · exact fun p pq pv pu => (long (.inl ⟨p,q,u,pq,vu,pv,pu,x,qu⟩)).elim
  exact fun p pr pv pw => (long (.inl ⟨p,r,w,pr,vw,pv,pw,y,rw⟩)).elim

variable [Fintype V]

noncomputable def shortRows (B : Board V Q) := univ.filter B.Short

omit [DecidableEq V] in
theorem tradeMass (cl : B.Stable L R f g) (budget : B.Budget L)
    (no : ∀ v, f v = g v → ∀ u w, ¬ B.Gain L R f g v u w) :
    B.mass L R f g ≤ Fintype.card Q * 4 + Fintype.card V + #(B.shortRows) * 3 := by
  have row (v) : #(univ.filter fun p => v ∈ B.marked L R f g p) ≤
      1 + (if B.Short v then 3 else 0) := by
    let M := univ.filter fun p => v ∈ B.marked L R f g p
    have get (p) (m : p ∈ M) : B.Mark L R f g p v := (mem_filter.mp (mem_filter.mp m).2).2
    by_cases small : B.Short v
    · have sub : M ⊆ univ.filter fun p => B.Touch p v :=
        fun p m => mem_filter.mpr ⟨mem_univ _,((get p m).free cl.1).1⟩
      rw [ite_eq_left small]
      exact (card_le_card sub).trans (budget4 budget v)
    rw [ite_eq_right small,Nat.add_zero]
    by_contra! many
    obtain ⟨q,mq,r,mr,qr⟩ := one_lt_card.mp many
    by_cases eq : f v = g v
    · obtain ⟨u,w,h⟩ := doubleMark cl.1 cl.2.1 budget (get q mq) (get r mr) qr small
      exact no v eq u w h
    obtain ⟨p,u,pq,vu,pv,pu,qv,qu,_⟩ := crossing cl budget eq (get q mq) (get r mr) qr
    exact small (.inl ⟨p,q,u,pq,vu,pv,pu,qv,qu⟩)
  have bd := sum_le_sum (s := univ) (fun q _ => weight cl.1 R g q)
  rw [sum_add_distrib (f := fun _ => 4),sum_const_nat (f := fun _ : Q => 4)
    (m := 4) (by intros; rfl),card_univ,transpose (B.marked L R f g)] at bd
  have le := sum_le_sum (s := univ) (fun v _ => row v)
  rw [sum_add_distrib,← sum_filter,sum_const_nat (f := fun _ : V => 1) (m := 1)
    (by intros; rfl),sum_const_nat (f := fun _ : V => 3) (m := 3)
    (by intros; rfl),card_univ,mul_one] at le
  unfold mass
  change _ ≤ Fintype.card V + #(B.shortRows) * 3 at le
  omega

omit [DecidableEq V] in
theorem gainOrBound (cl : B.Stable L R f g) (l : B.Budget L) (r : B.Budget R)
    (size : Fintype.card V = 2 * (Fintype.card Q + 1))
    (cost : #(univ.filter fun z : V × C => ¬ (L z.1 z.2 ∧ R z.1 z.2)) ≤ 8) :
    (∃ v u w, f v = g v ∧ (B.Gain L R f g v u w ∨ B.Gain R L g f v u w)) ∨
    Fintype.card V ≤ 4 * #(agree f g) + 3 * #(B.shortRows) + 4 := by
  by_cases yes : ∃ v u w, f v = g v ∧ (B.Gain L R f g v u w ∨ B.Gain R L g f v u w)
  · exact Or.inl yes
  right
  have a := tradeMass cl l (fun v e u w h => yes ⟨v,u,w,e,Or.inl h⟩)
  have b := tradeMass cl.flip r (fun v e u w h => yes ⟨v,u,w,e.symm,Or.inr h⟩)
  have := needed L R f g cost
  have := demand cl
  omega

end Fork.Board

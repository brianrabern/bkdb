import Splice

/-! A closer pair by changing a supporting row. -/
namespace Fork
open Finset Function
variable {V Q : Type*}
namespace Clique

def Pins (q : Clique V) (f : V → C) (i a : C) : Prop :=
  ∀ π, Injective π → q.Fits f π → π i = a

def Veto (q : Clique V) (f : V → C) (u : V) (a : C) : Prop :=
  ∃ i, u ∈ q.rows i ∧ q.Pins f i a

/-- Ports i,j are fixed. Every remaining port sees their two colors. -/
structure Pair (q : Clique V) (f : V → C) (i j a b : C) : Prop where
  ne : i ≠ j
  diff : a ≠ b
  left : q.Pins f i a
  right : q.Pins f j b
  rest : ∀ k, k ≠ i → k ≠ j → (q.rows k).image f = {a,b}

variable {q : Clique V} {f : V → C} {i j k a b : C} {v u : V}

theorem pair (good : q.Good f) (ne : i ≠ j) (l : q.Pins f i a) (r : q.Pins f j b) :
    q.Pair f i j a b := by
  obtain ⟨π,inj,ok⟩ := good
  have e := l π inj ok
  have d := r π inj ok
  have diff : a ≠ b := by rw [← e,← d]; exact inj.ne ne
  obtain ⟨W,w,cl,mov⟩ := flexible inj ok
  have off (p c) (h : q.Pins f p c) : p ∉ W := by
    intro m
    obtain ⟨ρ,s,g,n⟩ := mov p m
    exact n ((h ρ s g).trans (h π inj ok).symm)
  have ni := off i a l
  have nj := off j b r
  have eq : univ \ W = {i,j} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,ni,nj]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    simp [ne]; omega
  refine ⟨ne,diff,l,r,?_⟩
  intro k ki kj
  have m : k ∈ W := by
    by_contra n
    have : k ∈ ({i,j} : Finset C) := eq ▸ (show k ∈ univ \ W by simp [n])
    simp [ki,kj] at this
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (e ▸ cl k m i ni) (singleton_subset_iff.mpr (d ▸ cl k m j nj))
  simpa [diff] using (card_image_le (s := q.rows k) (f := f)).trans (q.cap k)

theorem Pair.flip (p : q.Pair f i j a b) : q.Pair f j i b a :=
  ⟨p.ne.symm,p.diff.symm,p.right,p.left,fun l lj li => (p.rest l li lj).trans (pair_comm _ _)⟩

theorem Pair.arrange (p : q.Pair f i j a b) (good : q.Good f)
    (ki : k ≠ i) (kj : k ≠ j) {c} (ca : c ≠ a) (cb : c ≠ b) :
    ∃ π, Injective π ∧ q.Fits f π ∧ π k = c := by
  obtain ⟨π,inj,ok⟩ := good
  obtain ⟨l,h⟩ := Finite.surjective_of_injective inj c
  have li : l ≠ i := fun e => ca (h.symm.trans (e ▸ p.left π inj ok : π l = a))
  have lj : l ≠ j := fun e => cb (h.symm.trans (e ▸ p.right π inj ok : π l = b))
  refine ⟨π ∘ Equiv.swap k l,inj.comp (Equiv.swap k l).injective,?_,by simp [h]⟩
  intro t w m
  rw [comp_apply]
  by_cases tk : t = k
  · subst t; rw [Equiv.swap_apply_left,h]
    intro e
    have : c ∈ (q.rows k).image f := mem_image.mpr ⟨w,m,e⟩
    simp [p.rest k ki kj,ca,cb] at this
  by_cases tl : t = l
  · subst t; rw [Equiv.swap_apply_right]
    intro e
    have : π k ∈ (q.rows l).image f := mem_image.mpr ⟨w,m,e⟩
    rw [p.rest l li lj,← p.left π inj ok,← p.right π inj ok] at this
    simp [inj.eq_iff,ki,kj] at this
  rw [Equiv.swap_apply_of_ne_of_ne tk tl]
  exact ok t w m

/-- Transfer a to k, ignoring the one entry v of color a there.
Swap with i, or go around i, j, k if i can only take b. -/
theorem Pair.transfer (p : q.Pair f i j a b) (good : q.Good f)
    (ki : k ≠ i) (kj : k ≠ j) (mv : v ∈ q.rows k) (va : f v = a) :
    ∃ ρ, Injective ρ ∧ ρ k = a ∧ ∀ t w, w ∈ q.rows t → w ≠ v → f w ≠ ρ t := by
  classical
  have only (w) (m : w ∈ q.rows k) (n : w ≠ v) : f w ≠ a := by
    have le := q.cap k
    have eq := eq_of_subset_of_card_le
      (show ({w,v} : Finset V) ⊆ q.rows k from insert_subset m (singleton_subset_iff.mpr mv))
      (by simpa [n] using le)
    have seen := p.rest k ki kj
    rw [← eq] at seen
    intro e
    have : b ∈ ({w,v} : Finset V).image f := by rw [seen]; simp
    simp [va,e,p.diff.symm] at this
  have alt (t) (z : C) : ∃ c, c ≠ z ∧ c ∉ (q.rows t).image f := by
    have le := (card_insert_le z ((q.rows t).image f)).trans
      (Nat.add_le_add_right (card_image_le.trans (q.cap t)) 1)
    obtain ⟨c,_,n⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert z ((q.rows t).image f)).card < (univ : Finset C).card by
        rw [card_univ,Fintype.card_fin]; omega)
    simpa using (show ∃ c, c ∉ insert z ((q.rows t).image f) from ⟨c,n⟩)
  by_cases escape : ∃ c, c ≠ a ∧ c ≠ b ∧ c ∉ (q.rows i).image f
  · obtain ⟨c,ca,cb,free⟩ := escape
    obtain ⟨π,inj,ok,e⟩ := p.arrange good ki kj ca cb
    refine ⟨π ∘ Equiv.swap k i,inj.comp (Equiv.swap k i).injective,
      by simp [p.left π inj ok],?_⟩
    intro t w m n
    rw [comp_apply]
    by_cases tk : t = k
    · subst t; rw [Equiv.swap_apply_left,p.left π inj ok]; exact only w m n
    by_cases ti : t = i
    · subst t; rw [Equiv.swap_apply_right,e]; exact fun d => free (mem_image.mpr ⟨w,m,d⟩)
    rw [Equiv.swap_apply_of_ne_of_ne tk ti]; exact ok t w m
  obtain ⟨d,da,free⟩ := alt i a
  have db : d = b := Classical.byContradiction fun n => escape ⟨d,da,n,free⟩
  subst d
  obtain ⟨c,cb,openJ⟩ := alt j b
  have ca : c ≠ a := by
    rintro rfl
    obtain ⟨π,inj,ok⟩ := good
    have fit : q.Fits f (π ∘ Equiv.swap i j) := by
      intro t w m
      rw [comp_apply]
      by_cases ti : t = i
      · subst t; rw [Equiv.swap_apply_left,p.right π inj ok]
        exact fun h => free (mem_image.mpr ⟨w,m,h⟩)
      by_cases tj : t = j
      · subst t; rw [Equiv.swap_apply_right,p.left π inj ok]
        exact fun h => openJ (mem_image.mpr ⟨w,m,h⟩)
      rw [Equiv.swap_apply_of_ne_of_ne ti tj]; exact ok t w m
    have hit := p.left _ (inj.comp (Equiv.swap i j).injective) fit
    rw [comp_apply,Equiv.swap_apply_left,p.right π inj ok] at hit
    exact p.diff hit.symm
  obtain ⟨π,inj,ok,e⟩ := p.arrange good ki kj ca cb
  let τ := (Equiv.swap j k).trans (Equiv.swap i j)
  have atK : (π ∘ τ) k = a := by simp [τ,p.left π inj ok]
  refine ⟨π ∘ τ,inj.comp τ.injective,atK,?_⟩
  intro t w m n
  by_cases tk : t = k
  · subst t; rw [atK]; exact only w m n
  simp only [comp_apply,τ,Equiv.trans_apply]
  by_cases tj : t = j
  · subst t
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ki kj,e]
    exact fun h => openJ (mem_image.mpr ⟨w,m,h⟩)
  rw [Equiv.swap_apply_of_ne_of_ne tj tk]
  by_cases ti : t = i
  · subst t; rw [Equiv.swap_apply_left,p.right π inj ok]
    exact fun h => free (mem_image.mpr ⟨w,m,h⟩)
  rw [Equiv.swap_apply_of_ne_of_ne ti tj]
  exact ok t w m

variable [DecidableEq V] {t : C}

theorem movable (good : q.Good f) (free : ¬ q.Veto f v t) :
    q.Good (update f v t) := by
  obtain ⟨π,inj,ok⟩ := good
  by_cases seen : ∃ l, v ∈ q.rows l
  · obtain ⟨l,m⟩ := seen
    have no : ¬ q.Pins f l t := fun h => free ⟨l,m,h⟩
    unfold Pins at no
    push Not at no
    obtain ⟨ρ,s,g,n⟩ := no
    refine ⟨ρ,s,?_⟩
    intro z w mw
    by_cases e : w = v
    · subst w; rw [update_self,q.unique mw m]; exact Ne.symm n
    rw [update_of_ne e]; exact g z w mw
  refine ⟨π,inj,?_⟩
  intro z w mw
  rw [update_of_ne (show w ≠ v by rintro rfl; exact seen ⟨z,mw⟩)]
  exact ok z w mw

/-- On a free port a change releases its old color at *every*
port other than its own. No assumption about the replacement color
except that it differs. -/
theorem Pair.release (p : q.Pair f i j a b) (good : q.Good f)
    (ki : k ≠ i) (kj : k ≠ j) (mv : v ∈ q.rows k) (ne : t ≠ f v)
    {l} (lk : l ≠ k) : ¬ q.Pins (update f v t) l (f v) := by
  have seen : f v ∈ (q.rows k).image f := mem_image.mpr ⟨v,mv,rfl⟩
  rw [p.rest k ki kj,mem_insert,mem_singleton] at seen
  have tr : ∃ ρ, Injective ρ ∧ ρ k = f v ∧ ∀ z w, w ∈ q.rows z → w ≠ v → f w ≠ ρ z := by
    rcases seen with h|h
    · rw [h]; exact p.transfer good ki kj mv h
    rw [h]; exact p.flip.transfer good kj ki mv h
  obtain ⟨ρ,inj,e,ok⟩ := tr
  intro pin
  apply lk
  apply inj
  rw [e]
  apply pin _ inj
  intro z w m
  by_cases eq : w = v
  · subst w; rw [update_self,q.unique m mv,e]; exact ne
  rw [update_of_ne eq]; exact ok z w m eq

/-- If v was on a fixed port, every old witness still works.
If it was on a free port, the old color can move there. -/
theorem Pair.no_new (p : q.Pair f i j a b) (good : q.Good f)
    (ne : t ≠ f v) (free : ¬ q.Veto f v t)
    (pin : q.Veto (update f v t) u (f v)) : q.Veto f u (f v) := by
  obtain ⟨l,m,h⟩ := pin
  refine ⟨l,m,?_⟩
  intro π inj ok
  by_cases stays : q.Fits (update f v t) π
  · exact h π inj stays
  unfold Fits at stays
  push Not at stays
  obtain ⟨k,w,mw,e⟩ := stays
  by_cases wv : w = v
  · subst w; rw [update_self] at e
    have ki : k ≠ i := by
      rintro rfl; exact free ⟨k,mw,by rw [e,p.left π inj ok]; exact p.left⟩
    have kj : k ≠ j := by
      rintro rfl; exact free ⟨k,mw,by rw [e,p.right π inj ok]; exact p.right⟩
    by_cases lk : l = k
    · subst l
      obtain ⟨σ,d,r,n⟩ := (show ∃ σ, Injective σ ∧ q.Fits f σ ∧ σ k ≠ t by
        by_contra! no; exact free ⟨k,mw,no⟩)
      have fit : q.Fits (update f v t) σ := by
        intro z u mu
        by_cases uv : u = v
        · subst u; rw [update_self,q.unique mu mw]; exact Ne.symm n
        rw [update_of_ne uv]; exact r z u mu
      exact (r k v mw (h σ d fit).symm).elim
    exact (p.release good ki kj mw ne lk h).elim
  rw [update_of_ne wv] at e
  exact (ok k w mw e).elim

end Clique

namespace Board
variable (B : Board V Q)

def Legal (L : V → C → Prop) (f : V → C) :=
  (∀ v, L v (f v)) ∧ ∀ q, (B.clique q).Good f

/-- No edit confined to two differing rows (possibly the same row)
can make the first agree. All previously equal rows stay untouched. -/
def Stable (L R : V → C → Prop) (f g : V → C) :=
  B.Legal L f ∧ B.Legal R g ∧ ∀ u v, f u ≠ g u → f v ≠ g v →
    ∀ h k, B.Legal L h → B.Legal R k →
    (∀ w, w ≠ u → w ≠ v → h w = f w ∧ k w = g w) → h u ≠ k u

def Rich (f : V → C) (q : Q) := ∃ i j a b, (B.clique q).Pair f i j a b

def Touch (q : Q) (v : V) := ∃ i, v ∈ (B.clique q).rows i

variable {B} {L R : V → C → Prop} {f g : V → C} {u v : V} {c t : C}
  {q : Q} {i j a b k : C}

theorem Stable.flip (cl : B.Stable L R f g) : B.Stable R L g f :=
  ⟨cl.2.1,cl.1,fun u v du dv h k left right same e =>
    cl.2.2 u v du.symm dv.symm k h right left
      (fun z m n => (same z m n).symm) e.symm⟩

variable [DecidableEq V]

theorem Legal.edit (ok : B.Legal L f) (allowed : L v c)
    (free : ∀ p, ¬ (B.clique p).Veto f v c) : B.Legal L (update f v c) := by
  constructor
  · intro w
    by_cases e : w = v
    · subst w; rwa [update_self]
    rw [update_of_ne e]; exact ok.1 w
  exact fun p => Clique.movable (ok.2 p) (free p)

omit [DecidableEq V] in
theorem Stable.cover (cl : B.Stable L R f g) (diff : f u ≠ g u)
    (lc : L u c) (rc : R u c) :
    (∃ p, (B.clique p).Veto f u c) ∨ (∃ p, (B.clique p).Veto g u c) := by
  classical
  by_contra! no
  apply cl.2.2 u u diff diff _ _ (cl.1.edit lc no.1) (cl.2.1.edit rc no.2)
  · intro w ne _
    simp [ne]
  simp

omit [DecidableEq V] in
/-- An old vote for f v at port i cannot be the only reason for
the disagreement at u if v can change and all other cliques shared by u,v are rich. -/
theorem Stable.redundant (cl : B.Stable L R f g)
    (diff : f v ≠ g v) (rich : ∀ p, p ≠ q → B.Touch p v → B.Touch p u → B.Rich f p)
    (lt : L v t) (ne : t ≠ f v) (free : ∀ p, ¬ (B.clique p).Veto f v t)
    (pair : (B.clique q).Pair f i j a b) (ki : k ≠ i) (kj : k ≠ j)
    (mv : v ∈ (B.clique q).rows k) (mu : u ∈ (B.clique q).rows i)
    (du : f u ≠ g u) (lc : L u (f v)) (rc : R u (f v)) :
    (∃ p, p ≠ q ∧ (B.clique p).Veto f u (f v)) ∨
    (∃ p, (B.clique p).Veto g u (f v)) := by
  classical
  have next : (∃ p, (B.clique p).Veto (update f v t) u (f v)) ∨
      (∃ p, (B.clique p).Veto g u (f v)) := by
    by_contra! no
    apply cl.2.2 u v du diff _ _ ((cl.1.edit lt free).edit lc no.1) (cl.2.1.edit rc no.2)
    · intro w m n
      simp [m,n]
    simp
  rcases next with ⟨p,h⟩|h
  · left
    have pq : p ≠ q := by
      rintro rfl
      obtain ⟨l,m,pin⟩ := h
      rw [(B.clique p).unique m mu] at pin
      exact pair.release (cl.1.2 p) ki kj mv ne (Ne.symm ki) pin
    refine ⟨p,pq,?_⟩
    by_cases seen : B.Touch p v
    · have hu : B.Touch p u := by obtain ⟨l,m,_⟩ := h; exact ⟨l,m⟩
      obtain ⟨_,_,_,_,d⟩ := rich p pq seen hu
      exact d.no_new (cl.1.2 p) ne (free p) h
    obtain ⟨l,m,pin⟩ := h
    refine ⟨l,m,fun π inj ok => pin π inj ?_⟩
    intro z w mw
    rw [update_of_ne (show w ≠ v by rintro rfl; exact seen ⟨z,mw⟩)]
    exact ok z w mw
  exact Or.inr h

open scoped Classical in
omit [DecidableEq V] in
theorem opportunity [Fintype Q] (ok : B.Legal L f) (v : V)
    (deg : ∀ I : Finset Q, (∀ p ∈ I, B.Touch p v) →
      I.card ≤ (univ.filter (L v)).card)
    {q r : Q} (qr : q ≠ r) (mq : B.Touch q v) (mr : B.Touch r v)
    (fq : ∀ z, ¬ (B.clique q).Veto f v z) (fr : ∀ z, ¬ (B.clique r).Veto f v z) :
    ∃ t, L v t ∧ t ≠ f v ∧ ∀ p, ¬ (B.clique p).Veto f v t := by
  classical
  let I := univ.filter fun p => B.Touch p v
  let J := I \ {q,r}
  choose π inj fits using (show ∀ p, ∃ π, Injective π ∧ (B.clique p).Fits f π from ok.2)
  let port := fun p => if h : B.Touch p v then h.choose else (0 : C)
  let F := fun p => π p (port p)
  have inc : ({q,r} : Finset Q) ⊆ I := by simp [I,insert_subset_iff,mq,mr]
  have sz := card_sdiff_add_card_eq_card inc
  rw [card_pair qr] at sz
  have d := deg I (fun _ m => (mem_filter.mp m).2)
  have small := (card_insert_le (f v) (J.image F)).trans (Nat.add_le_add_right card_image_le 1)
  obtain ⟨c,m,n⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert (f v) (J.image F)).card < (univ.filter (L v)).card by
      change J.card + 2 = I.card at sz
      omega)
  rw [mem_insert,not_or] at n
  refine ⟨c,(mem_filter.mp m).2,n.1,?_⟩
  intro p hit
  have pq : p ≠ q := fun e => fq c (e ▸ hit)
  have pr : p ≠ r := fun e => fr c (e ▸ hit)
  obtain ⟨l,mv,pin⟩ := hit
  have see : B.Touch p v := ⟨l,mv⟩
  apply n.2
  refine mem_image.mpr ⟨p,by simp [J,I,pq,pr,see],?_⟩
  have e : port p = l := by
    rw [show port p = see.choose by simp [port,see]]
    exact (B.clique p).unique see.choose_spec mv
  simpa [F,e] using pin _ (inj p) (fits p)

end Board
end Fork

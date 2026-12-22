import Branch.Merge

/-! High neighbours of the identified vertex and the two ends that can supply them. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

namespace Fork
variable (f : Fork E T x y) {a b c w : V}
include f
local notation "J" => ident E T x y

omit f in
theorem old (na : a ≠ x) (nb : b ≠ x) (e : OAdj J a b) : OAdj E a b :=
  ⟨e.1,(mem_of_mem_ident e.2 (by simp [na.symm,nb.symm])).1⟩

def Side (E : Finset (Finset V)) (x y w : V) := OAdj E x w ∨ OAdj E y w

theorem origin (e : OAdj J x w) : Side E x y w ∨
    ∃ g ∈ extAt E T x ∩ extAt E T y, sig x y g = {x,w} := by
  obtain ⟨g,m,d,eq⟩ := mem_ident.mp e.2
  by_cases n : y ∈ g
  · by_cases l : x ∈ g
    · exact Or.inr ⟨g,mem_inter.mpr ⟨mem_filter.mpr ⟨m,l,d⟩,mem_filter.mpr ⟨m,n,d⟩⟩,eq⟩
    have t := eq_pair_of_sig n l e.1.symm eq
    rw [t] at m
    exact Or.inl (Or.inr ⟨ne_of_pair_mem f.M.wf m,m⟩)
  rw [sig_of_notMem n] at eq
  exact Or.inl (Or.inl ⟨e.1,eq ▸ m⟩)

theorem side (r : High J x) (e : OAdj J x w) : Side E x y w := by
  rcases f.origin e with t|⟨g,m,_⟩
  · exact t
  have := card_pos.mpr (show (extAt E T x ∩ extAt E T y).Nonempty from ⟨g,m⟩)
  have := f.charge
  have := r.2
  omega

theorem eitherSide (p : OAdj J x a) (q : OAdj J x b) (n : a ≠ b) :
    Side E x y a ∨ Side E x y b := by
  rcases f.origin p with t|⟨g,m,k⟩
  · exact Or.inl t
  rcases f.origin q with t|⟨e,s,l⟩
  · exact Or.inr t
  have d := f.charge
  have := le_hdeg_of_rem f.valid f.noncol f.rx
  have eq := card_le_one.mp (by omega : (extAt E T x ∩ extAt E T y).card ≤ 1) g m e s
  subst g
  exact False.elim (n (b2_pair_inj p.1.symm (k.symm.trans l)))

theorem unique (ra : High J a) (rb : High J b) (na : a ≠ x) (nb : b ≠ x) (n : a ≠ b) :
    (OAdj E x a → OAdj E x b → False) ∧ (OAdj E y a → OAdj E y b → False) := by
  obtain ⟨h,m,hh⟩ := f.high
  have ha : h ≠ a := fun e => (f.back ra.1 na).2.1 (e ▸ m)
  have hb : h ≠ b := fun e => (f.back rb.1 nb).2.1 (e ▸ m)
  exact ⟨fun p q => f.M.chain.two f.hx hh (f.hi ra) (f.hi rb) (f.ex _ m).symm p q ha hb n,
    fun p q => f.M.chain.two f.hy hh (f.hi ra) (f.hi rb) (f.ey _ m).symm p q ha hb n⟩

theorem split (r : High J x) (ra : High J a) (rb : High J b)
    (p : OAdj J x a) (q : OAdj J x b) (n : a ≠ b) :
    (OAdj E x a ∧ OAdj E y b) ∨ (OAdj E x b ∧ OAdj E y a) := by
  have l := f.unique ra rb p.1.symm q.1.symm n
  rcases f.side r p with i|i <;> rcases f.side r q with j|j
  · exact False.elim (l.1 i j)
  · exact Or.inl ⟨i,j⟩
  · exact Or.inr ⟨j,i⟩
  exact False.elim (l.2 i j)

theorem twoX (r : High J x) (ra : High J a) (rb : High J b) (rc : High J c)
    (p : OAdj J x a) (q : OAdj J x b) (s : OAdj J x c) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : False := by
  have u := f.unique ra rc p.1.symm s.1.symm ac
  have v := f.unique rb rc q.1.symm s.1.symm bc
  rcases f.split r ra rb p q ab with ⟨i,j⟩|⟨i,j⟩ <;> rcases f.side r s with k|k
  · exact u.1 i k
  · exact v.2 j k
  · exact v.1 i k
  exact u.2 j k

theorem noThird (ra : High J a) (rb : High J b) (rc : High J c)
    (na : a ≠ x) (nb : b ≠ x) (nc : c ≠ x) (p : OAdj J a b) (q : OAdj J a c)
    (bc : b ≠ c) (s : Side E x y a) : False := by
  have i := old na nb p
  have j := old na nc q
  rcases s with l|l
  · exact f.M.chain.two (f.hi ra) (f.hi rb) (f.hi rc) f.hx i j l.symm bc nb nc
  exact f.M.chain.two (f.hi ra) (f.hi rb) (f.hi rc) f.hy i j l.symm bc
    (f.back rb.1 nb).2.2 (f.back rc.1 nc).2.2

theorem two (rw : High J w) (ra : High J a) (rb : High J b) (rc : High J c)
    (p : OAdj J w a) (q : OAdj J w b) (s : OAdj J w c) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : False := by
  by_cases n : w = x
  · subst w
    exact f.twoX rw ra rb rc p q s ab ac bc
  by_cases u : a = x
  · subst a
    exact f.noThird rw rb rc n ab.symm ac.symm q s bc (f.side ra p.symm)
  by_cases v : b = x
  · subst b
    exact f.noThird rw ra rc n ab bc.symm p s ac (f.side rb q.symm)
  by_cases t : c = x
  · subst c
    exact f.noThird rw ra rb n ac bc p q ab (f.side rc s.symm)
  exact f.M.chain.two (f.hi rw) (f.hi ra) (f.hi rb) (f.hi rc)
    (old n u p) (old n v q) (old n t s) ab ac bc

end Fork
end BK9.Branch

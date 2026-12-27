import TwoBit
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-! One flexible root suffices. A constraint forbids the 2+2 splits
of four signed bits. If each switch occurs in at most two constraints,
a simultaneous assignment exists. Signs need not be opposite. -/
namespace Spare.Groups
open Finset TwoBit
variable {I B : Type*} [DecidableEq I] [DecidableEq B]
  (g : B → Fin 4 → I) (s : B → Fin 4 → Bool)

def Touch (x y : B) := ∃ i j, g x i = g y j

def Connected (S : Finset B) := ∀ T ⊂ S, T.Nonempty →
  ∃ x ∈ T, ∃ y ∈ S, y ∉ T ∧ Touch g x y

def Good (z : I → Bool) (x : B) :=
  parity (fun i => s x i ^^ z (g x i)) = true ∨
  ∀ i, (s x i ^^ z (g x i)) = false

def Twice : Prop := ∀ x y z i j k, g x i = g y j → g x i = g z k →
  x = y ∨ x = z ∨ y = z

omit [DecidableEq I] [DecidableEq B] in
theorem sym {x y} (e : Touch g x y) : Touch g y x := by
  obtain ⟨i,j,h⟩ := e
  exact ⟨j,i,h.symm⟩

omit [DecidableEq I] in
theorem grow {S : Finset B} (con : Connected g S) {x y : B}
    (m : x ∈ S) (e : Touch g x y) : Connected g (insert y S) := by
  intro T sub ne
  by_contra! no
  have step (a b) (ha : a ∈ T) (hb : b ∈ insert y S) (ab : Touch g a b) : b ∈ T :=
    by_contra fun n => no a ha b hb n ab
  have non : (T ∩ S).Nonempty := by
    obtain ⟨z,hz⟩ := ne
    rcases mem_insert.mp (sub.1 hz) with rfl | k
    · exact ⟨_,mem_inter.mpr ⟨step _ _ hz (mem_insert_of_mem m) (sym g e),m⟩⟩
    · exact ⟨_,mem_inter.mpr ⟨hz,k⟩⟩
  have st : S ⊆ T := by
    by_contra n
    obtain ⟨a,ha,b,hb,miss,link⟩ :=
      con _ ⟨inter_subset_right,fun h => n (h.trans inter_subset_left)⟩ non
    exact miss (mem_inter.mpr
      ⟨step _ _ (mem_inter.mp ha).1 (mem_insert_of_mem hb) link,hb⟩)
  exact sub.2 (insert_subset (step _ _ (st m) (mem_insert_self _ _) e) st)

omit [DecidableEq I] in
theorem leaf {S : Finset B} (con : Connected g S) (two : 2 ≤ S.card) :
    ∃ x ∈ S, Connected g (S.erase x) ∧ ∃ y ∈ S.erase x, Touch g y x := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
  classical
  let F := S.powerset.filter fun T => T.Nonempty ∧ T ⊂ S ∧ Connected g T
  have m : {a} ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),
      singleton_nonempty _,⟨singleton_subset_iff.mpr ha,fun e => ?_⟩,?_⟩
    · have := card_le_card e
      simp at this
      omega
    · intro T sub ne
      have := card_lt_card sub
      have := card_pos.mpr ne
      simp_all only [card_singleton]
      omega
  obtain ⟨T,hT,best⟩ := exists_max_image F card ⟨_,m⟩
  obtain ⟨_,hne,ss,ok⟩ := mem_filter.mp hT
  obtain ⟨y,my,x,mx,n,l⟩ := con T ss hne
  have st : S ⊆ insert x T := by
    by_contra bad
    have h := insert_subset mx ss.1
    exact (best _ (mem_filter.mpr ⟨mem_powerset.mpr h,insert_nonempty _ _,
      ⟨h,bad⟩,grow g ok my l⟩)).not_gt (card_lt_card (ssubset_insert n))
  have eq : S.erase x = T := by
    rw [show S = insert x T from Subset.antisymm st (insert_subset mx ss.1)]
    simp [n]
  exact ⟨x,mx,eq.symm ▸ ok,y,eq.symm ▸ my,l⟩

omit [DecidableEq B] in
theorem choose (inj : ∀ x, Function.Injective (g x))
    (x : B) (i : Fin 4) (z : I → Bool) :
    ∃ b, Good g s (Function.update z (g x i) b) x := by
  by_cases h : Good g s z x
  · exact ⟨z (g x i),by simpa using h⟩
  refine ⟨!(z (g x i)),Or.inl ?_⟩
  have old : parity (fun j => s x j ^^ z (g x j)) = false := by
    cases e : parity (fun j => s x j ^^ z (g x j)) with
    | false => rfl
    | true => exact (h (.inl e)).elim
  have eq : (fun j => s x j ^^ Function.update z (g x i) (!(z (g x i))) (g x j)) =
      fun j => (s x j ^^ z (g x j)) ^^ decide (j = i) := by
    funext j
    by_cases e : j = i
    · subst j
      simp
    · simp [Function.update_of_ne ((inj x).ne e),e]
  rw [eq,TwoBit.add,old]
  fin_cases i <;> rfl

omit [DecidableEq I] [DecidableEq B] in
theorem keep {x : B} {z : I → Bool} (h : Good g s z x) {z' : I → Bool}
    (same : ∀ i, z' (g x i) = z (g x i)) : Good g s z' x := by
  simpa only [Good,same] using h

/- Initialize x with four equal bits. Work back toward y in the connected
remainder. Only y may disturb x, and only in one position. -/
omit [DecidableEq B] in
theorem absorb (inj : ∀ x, Function.Injective (g x)) (tw : Twice g)
    (x y : B) (S : Finset B) (out : x ∉ S) (hy : y ∈ S)
    (link : Touch g y x) (con : Connected g S) :
    ∃ z, Good g s z x ∧ ∀ t ∈ S, Good g s z t := by
  classical
  let z₀ := fun u => if h : ∃ i, g x i = u then s x h.choose else false
  have init (i) : (s x i ^^ z₀ (g x i)) = false := by
    have e : ∃ j, g x j = g x i := ⟨i,rfl⟩
    simp [z₀,e,inj x e.choose_spec]
  have work (T : Finset B) (sub : T ⊆ S) (miss : y ∉ T) :
      ∃ z, (∀ i, (s x i ^^ z (g x i)) = false) ∧ ∀ t ∈ T, Good g s z t := by
    induction T using Finset.strongInductionOn
    rename_i T ih
    by_cases ne : T.Nonempty
    · obtain ⟨v,hv,w,hw,away,i,j,l⟩ := con T ⟨sub,fun e => miss (e hy)⟩ ne
      obtain ⟨z,zero,good⟩ := ih _ (erase_ssubset hv) ((erase_subset _ _).trans sub)
        (fun m => miss (mem_erase.mp m).2)
      obtain ⟨b,ok⟩ := choose g s inj v i z
      have free (u : B) (nv : v ≠ u) (nw : w ≠ u) (k) : g u k ≠ g v i := by
        intro e
        exact (tw _ _ _ _ _ _ l e.symm).elim (fun a => away (a ▸ hv))
          (fun h => h.elim nv nw)
      refine ⟨Function.update z (g v i) b,?_,?_⟩
      · intro k
        rw [Function.update_of_ne (free x (fun e => out (e ▸ sub hv))
          (fun e => out (e ▸ hw)) k)]
        exact zero k
      intro u hu
      by_cases eq : u = v
      · exact eq.symm ▸ ok
      exact keep g s (good u (mem_erase.mpr ⟨eq,hu⟩)) (fun k =>
        Function.update_of_ne (free u (Ne.symm eq) (fun h => away (h.symm ▸ hu)) k) _ _)
    · exact ⟨z₀,init,fun t ht => (ne ⟨t,ht⟩).elim⟩
  obtain ⟨z,zero,good⟩ := work (S.erase y) (erase_subset _ _) (notMem_erase _ _)
  obtain ⟨i,j,l⟩ := link
  obtain ⟨b,ok⟩ := choose g s inj y i z
  let z' := Function.update z (g y i) b
  refine ⟨z',?_,?_⟩
  · have rest (k) (ne : k ≠ j) : (s x k ^^ z' (g x k)) = false := by
      have diff : g x k ≠ g y i := fun e => ne (inj x (e.trans l))
      simpa [z',Function.update_of_ne diff] using zero k
    by_cases eq : (s x j ^^ z' (g x j)) = false
    · exact .inr fun k => if h : k = j then h.symm ▸ eq else rest k h
    have h : (fun k => s x k ^^ z' (g x k)) = fun k => decide (k = j) := by
      funext k
      by_cases e : k = j
      · subst k
        simpa using eq
      simp [rest k e,e]
    left
    rw [h]
    fin_cases j <;> rfl
  intro u hu
  by_cases eq : u = y
  · exact eq.symm ▸ ok
  apply keep g s (good u (mem_erase.mpr ⟨eq,hu⟩))
  intro k
  apply Function.update_of_ne
  intro e
  rcases tw _ _ _ _ _ _ l e.symm with a|a|a
  · exact out (a ▸ hy)
  · exact eq a.symm
  · exact out (a.symm ▸ hu)

omit [DecidableEq B] in
theorem assign (inj : ∀ x, Function.Injective (g x)) (tw : Twice g) (S : Finset B) :
    ∃ z, ∀ t ∈ S, Good g s z t := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases ne : S.Nonempty
  · by_cases con : Connected g S
    · by_cases two : 2 ≤ S.card
      · obtain ⟨x,m,h,y,n,l⟩ := leaf g con two
        obtain ⟨z,ok,rest⟩ := absorb g s inj tw x y _ (notMem_erase _ _) n l h
        exact ⟨z,fun t mt => if e : t = x then e.symm ▸ ok
          else rest _ (mem_erase.mpr ⟨e,mt⟩)⟩
      obtain ⟨x,m⟩ := ne
      obtain ⟨b,ok⟩ := choose g s inj x 0 (fun _ => false)
      refine ⟨Function.update (fun _ => false) (g x 0) b,?_⟩
      intro t mt
      rw [← card_le_one_iff.mp (by omega : S.card ≤ 1) m mt]
      exact ok
    unfold Connected at con
    push Not at con
    obtain ⟨T,sub,nt,no⟩ := con
    obtain ⟨u,hu⟩ := ih T sub
    obtain ⟨v,hv⟩ := ih (S \ T) ⟨sdiff_subset,by
      obtain ⟨x,m⟩ := nt
      exact fun h => (mem_sdiff.mp (h (sub.1 m))).2 m⟩
    refine ⟨fun a => if ∃ x ∈ T, ∃ i, g x i = a then u a else v a,?_⟩
    intro t mt
    by_cases e : t ∈ T
    · exact keep g s (hu _ e) (fun i => ite_eq_left ⟨t,e,i,rfl⟩)
    apply keep g s (hv t (mem_sdiff.mpr ⟨mt,e⟩))
    intro i
    apply ite_eq_right
    rintro ⟨x,m,j,h⟩
    exact no x m t mt e ⟨j,i,h⟩
  · exact ⟨fun _ => false,fun t m => (ne ⟨t,m⟩).elim⟩

omit [DecidableEq B] in
/-- Each group of lows reads the same half of each of its four cliques.
There is no bound on the number of lows per group. -/
theorem color [Fintype B] {L : Type*} (group : L → B)
    (cl : L → Fin 4 → I) (p : L → Fin 4 → Color)
    (inj : ∀ x, Function.Injective (g x)) (tw : Twice g)
    (supports : ∀ r i, cl r i = g (group r) i)
    (halves : ∀ r i, (p r i).2 = s (group r) i) : Colorable cl p := by
  classical
  obtain ⟨z,hz⟩ := assign g s inj tw univ
  let high := paint (fun _ => false) (fun _ => false) z
  have miss (r : L) : ∃ c : Color, ∀ i, c ≠ high (cl r i) (p r i) := by
    rcases hz (group r) (mem_univ _) with odd|zero
    · apply missing
      right
      simp only [high,paint,supports,halves]
      exact odd
    · refine ⟨(false,true),fun i e => ?_⟩
      have h := congrArg Prod.snd e
      simp only [high,paint,supports,halves,zero] at h
      contradiction
  exact ⟨high,fun r => (miss r).choose,proper _ _ _,fun r => (miss r).choose_spec⟩

#print axioms assign
#print axioms color
end Spare.Groups

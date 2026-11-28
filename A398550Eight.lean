import Std

/-! Exact eighth term of OEIS A398550 (Keisuke Hidaka).
The conjectured number is from https://oeis.org/A398550.
All computations use unbounded naturals. -/
namespace A398550

def target : Nat := 23461703336496719140483553681190653775644680508729640

/-- A representation of p/q with weights ws, sorted by increasing denominator.
The first and last denominators are x and y. The depth counts terms minus one.
After w/x the exact remaining fraction is (x*p-w*q)/(q*x). -/
inductive Solution : Nat → List Nat → Nat → Nat → Nat → Nat → Prop
  | last {w p q x} (positive : 0 < x) (eqn : x*p = w*q) :
      Solution 0 [w] p q x x
  | cons {d ws w p q x z y} (mem : w ∈ ws) (positive : 0 < x)
      (increasing : x < z) (residual : w*q < x*p)
      (rest : Solution d (ws.erase w) (x*p-w*q) (q*x) z y) :
      Solution (d+1) ws p q x y

private theorem eraseSum {ws : List Nat} {w : Nat} (h : w ∈ ws) :
    w + (ws.erase w).sum = ws.sum := by
  induction ws with
  | nil => simp at h
  | cons a l ih =>
    by_cases he : a = w
    · subst a; simp
    · have hm : w ∈ l := by simpa [List.mem_cons, Ne.symm he] using h
      simp [List.erase_cons_head, List.erase_cons_tail, he, Ne.symm he, ← ih hm,
        Nat.add_left_comm] 

private theorem firstBound (h : Solution d ws p q x y) : x*p ≤ ws.sum*q := by
  induction h with
  | last pos eqn => simpa using Nat.le_of_eq eqn
  | @cons d ws w p q x z y hm hx hlt hr rest ih =>
    have hmul := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)) ih
    rw [Nat.mul_comm x, ← Nat.mul_assoc] at hmul
    have hsub := Nat.le_of_mul_le_mul_right hmul hx
    rw [← eraseSum hm, Nat.add_mul]
    omega

/-- Uniform bound on the last denominator. The true residual numerator is
at least P, its denominator at most Q, and the remaining weights sum to ≤ S. -/
def cap : Nat → Nat → Nat → Nat → Nat
  | 0, s, p, q => s*q/p
  | d+1, s, p, q => cap d s 1 (q*(s*q/p))

private theorem firstUpper (h : Solution d ws p q x y)
    (hp : 0 < P) (hp' : P ≤ p) (hq : q ≤ Q) (hs : ws.sum ≤ S) :
    x ≤ S*Q/P := by
  exact (Nat.le_div_iff_mul_le hp).mpr
    (Nat.le_trans (Nat.mul_le_mul_left x hp')
      (Nat.le_trans (firstBound h) (Nat.mul_le_mul hs hq)))

private theorem capSound (h : Solution d ws p q x y)
    (hp : 0 < P) (hp' : P ≤ p) (hq : q ≤ Q) (hs : ws.sum ≤ S) :
    y ≤ cap d S P Q := by
  induction h generalizing P Q with
  | last pos eqn => exact firstUpper (.last pos eqn) hp hp' hq hs
  | @cons d ws w p q x z y hm hx hlt hr rest ih =>
    have first := firstUpper (.cons hm hx hlt hr rest) hp hp' hq hs
    apply ih (P := 1) (Q := Q*(S*Q/P)) (by decide) (by omega)
      (Nat.mul_le_mul hq first)
    have := eraseSum hm
    omega

/-- Cover an inclusive interval by certified bounds or individual checks.
Running out of subdivision fuel returns false. -/
def cover (prune : Nat → Nat → Bool) (point : Nat → Bool) :
    Nat → Nat → Nat → Bool
  | fuel, l, h =>
    if h < l then true else if prune l h then true else
    if l = h then point l else
    match fuel with
    | 0 => false
    | f+1 => let m := (l+h)/2
             cover prune point f l m && cover prune point f (m+1) h

private theorem coverSound {prune : Nat → Nat → Bool} {point : Nat → Bool}
    {x : Nat} {R : Prop}
    (hb : ∀ l h, l ≤ x → x ≤ h → prune l h = true → R)
    (ht : point x = true → R) (f l h : Nat)
    (hl : l ≤ x) (hh : x ≤ h) (hc : cover prune point f l h = true) : R := by
  induction f generalizing l h with
  | zero =>
    simp only [cover, if_neg (show ¬ h < l by omega)] at hc
    split at hc
    · exact hb _ _ hl hh (by assumption)
    · split at hc
      · have : l = x := by omega
        subst x; exact ht hc
      · contradiction
  | succ f ih =>
    simp only [cover, if_neg (show ¬ h < l by omega)] at hc
    split at hc
    · exact hb _ _ hl hh (by assumption)
    · split at hc
      · have : l = x := by omega
        subst x; exact ht hc
      · have hh' := Bool.and_eq_true_iff.mp hc
        by_cases hm : x ≤ (l+h)/2
        · exact ih _ _ hl hm hh'.1
        · exact ih _ _ (by omega) hh hh'.2

def certify : Nat → List Nat → Nat → Nat → Nat → Bool
  | 0, ws, p, q, _ => decide (ws.sum*q/p ≤ target)
  | d+1, ws, p, q, lo => ws.all fun w =>
      let left := max lo (w*q/p+1)
      let right := ws.sum*q/p
      let rem := ws.erase w
      cover (fun l h => decide (w*q < l*p ∧ cap d rem.sum (l*p-w*q) (q*h) ≤ target))
        (fun x => certify d rem (x*p-w*q) (q*x) (x+1))
        128 left right

private theorem certifySound (h : Solution d ws p q x y) (hp : 0 < p)
    (hl : lo ≤ x) (hc : certify d ws p q lo = true) : y ≤ target := by
  induction h generalizing lo with
  | last pos eqn =>
    have hh := firstUpper (.last pos eqn) hp (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    exact Nat.le_trans hh (of_decide_eq_true hc)
  | @cons d ws w p q x z y hm hx hlt hr rest ih =>
    have hf := List.all_eq_true.mp hc w hm
    have lower := (Nat.div_lt_iff_lt_mul hp).mpr hr
    have upper := firstUpper (.cons hm hx hlt hr rest) hp (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _)
    apply coverSound (x := x) _ _ _ _ _ (Nat.max_le.mpr ⟨hl,lower⟩) upper hf
    · intro l h hl' hh checked
      have ⟨hpos, hcap⟩ := of_decide_eq_true checked
      exact Nat.le_trans (capSound rest (P := l*p-w*q) (Q := q*h)
        (by omega) (Nat.sub_le_sub_right (Nat.mul_le_mul_right p hl') _)
        (Nat.mul_le_mul_left _ hh) (Nat.le_refl _)) hcap
    · intro hpoint
      exact ih (by omega) hlt hpoint

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : certify 7 [1,2,3,4,5,6,7,8] 8 1 1 = true := by decide +kernel

abbrev Term := Nat × Nat

def weights : List Nat := [1,2,3,4,5,6,7,8]

/-- Sum after clearing a common denominator C. -/
def scaled (C : Nat) (ts : List Term) : Nat :=
  (ts.map fun e => e.1*(C/e.2)).sum

/-- In any order, the weights must be a permutation of 1,...,8 and the
positive denominators distinct. The last equation is exactly Σ w/x = 8. -/
def Admissible (ts : List Term) : Prop :=
  (ts.map Prod.fst).Perm weights ∧ (ts.map Prod.snd).Nodup ∧
  ∃ C > 0, (∀ e ∈ ts, 0 < e.2 ∧ e.2 ∣ C) ∧ scaled C ts = 8*C

private theorem scaled_perm {xs ys : List Term} (h : xs.Perm ys) :
    scaled C xs = scaled C ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => simpa [scaled] using congrArg (fun z => a.1*(C/a.2)+z) ih
  | swap a b l => simp [scaled,Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem splitEq {w x tail p q C : Nat} (hd : x ∣ C)
    (he : (w*(C/x)+tail)*q = p*C) :
    x*p*C = w*q*C + tail*(q*x) := by
  calc
    x*p*C = (p*C)*x := by ac_rfl
    _ = ((w*(C/x)+tail)*q)*x := by rw [he]
    _ = w*q*((C/x)*x) + tail*(q*x) := by
      simp only [Nat.add_mul]; ac_rfl
    _ = _ := by rw [Nat.div_mul_cancel hd]

private theorem embed {a : Term} {ts : List Term} {C : Nat} (hC : 0 < C) :
    ∀ {ws p q : _}, 0 < q →
    ((a::ts).map Prod.fst).Perm ws →
    (a::ts).Pairwise (fun e f => e.2 < f.2) →
    (∀ e ∈ a::ts, 0 < e.1 ∧ 0 < e.2 ∧ e.2 ∣ C) →
    scaled C (a::ts)*q = p*C →
    ∃ y, Solution ts.length ws p q a.2 y ∧ ∀ e ∈ a::ts, e.2 ≤ y := by
  induction ts generalizing a with
  | nil =>
    intro ws p q hq hw _ hv he
    have ⟨_,hx,hd⟩ := hv a (by simp)
    have hws := hw.symm.eq_singleton
    subst ws
    have he' : (a.1*(C/a.2)+0)*q = p*C := by simpa [scaled] using he
    have h := splitEq hd he'
    simp only [Nat.zero_mul,Nat.add_zero] at h
    exact ⟨a.2,.last hx (Nat.eq_of_mul_eq_mul_right hC h),by simp⟩
  | cons b bs ih =>
    intro ws p q hq hw hs hv he
    have ⟨_,hx,hd⟩ := hv a (by simp)
    have hm : a.1 ∈ ws := hw.mem_iff.mp (by simp)
    have hperm : ((b::bs).map Prod.fst).Perm (ws.erase a.1) := by
      simpa using hw.erase a.1
    have hsort := List.pairwise_cons.mp hs
    have hvalid := fun e (h : e ∈ b::bs) => hv e (List.mem_cons_of_mem a h)
    have ⟨hb,_,hbdiv⟩ := hvalid b (by simp)
    have hcdiv : 0 < C/b.2 := by
      have := Nat.div_mul_cancel hbdiv
      by_cases hz : C/b.2 = 0
      · rw [hz, Nat.zero_mul] at this; omega
      · exact Nat.pos_of_ne_zero hz
    have htail : 0 < scaled C (b::bs) := by
      have := Nat.mul_pos hb hcdiv
      simp only [scaled,List.map_cons,List.sum_cons]; omega
    have he' : (a.1*(C/a.2)+scaled C (b::bs))*q = p*C := by
      simpa [scaled] using he
    have h := splitEq hd he'
    have hpos := Nat.mul_pos htail (Nat.mul_pos hq hx)
    have hr : a.1*q < a.2*p := by
      exact Nat.lt_of_mul_lt_mul_right (show a.1*q*C < a.2*p*C by omega)
    have he'' : scaled C (b::bs)*(q*a.2) = (a.2*p-a.1*q)*C := by
      rw [Nat.sub_mul]; omega
    obtain ⟨y,rest,hy⟩ := ih (Nat.mul_pos hq hx) hperm hsort.2 hvalid he''
    have hab := hsort.1 b (by simp)
    refine ⟨y,.cons hm hx hab hr rest,?_⟩
    intro e hm'
    rcases List.mem_cons.mp hm' with rfl | hmem
    · exact Nat.le_trans (Nat.le_of_lt hab) (hy b (by simp))
    · exact hy _ hmem

theorem upper {ts : List Term} (h : Admissible ts) {e : Term} (he : e ∈ ts) :
    e.2 ≤ target := by
  obtain ⟨hw,hn,C,hC,hv,hsum⟩ := h
  let leD := fun (a b : Term) => decide (a.2 ≤ b.2)
  let sorted := ts.mergeSort leD
  have perm := List.mergeSort_perm ts leD
  have order : sorted.Pairwise (fun a b => leD a b = true) :=
    List.sorted_mergeSort (by simp [leD]; omega) (by simp [leD]; omega) ts
  have distinct : sorted.Pairwise (fun a b => a.2 ≠ b.2) :=
    List.pairwise_map.mp ((perm.map Prod.snd).nodup_iff.mpr hn)
  have strict := order.imp₂ (T := fun (a b : Term) => a.2 < b.2)
    (fun _ _ h₁ h₂ => Nat.lt_of_le_of_ne (of_decide_eq_true h₁) h₂) distinct
  have wperm : (sorted.map Prod.fst).Perm weights := (perm.map Prod.fst).trans hw
  have val : ∀ a ∈ sorted, 0 < a.1 ∧ 0 < a.2 ∧ a.2 ∣ C := by
    intro a ha
    have hm := wperm.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) ha)
    have hp : 0 < a.1 := by simp [weights] at hm; omega
    exact ⟨hp, hv a (perm.mem_iff.mp ha)⟩
  have hsum' : scaled C sorted * 1 = 8*C := by
    rw [Nat.mul_one, scaled_perm perm, hsum]
  have hmem : e ∈ sorted := perm.mem_iff.mpr he
  generalize hl : sorted = l at strict wperm val hsum' hmem
  cases l with
  | nil => simp at hmem
  | cons a rest =>
    have len := wperm.length_eq
    simp [weights] at len
    obtain ⟨y,rep,hmax⟩ := embed hC (by decide : 0 < 1) wperm strict val hsum'
    have hx := (val a (by simp)).2.1
    rw [show rest.length = 7 by omega] at rep
    exact Nat.le_trans (hmax e hmem) (certifySound rep (by decide) hx checked)

def witness : List Term := [(7,1),
  (8,9),
  (6,55),
  (5,2476),
  (4,4902481),
  (3,18025736289661),
  (1,108309056261461163053068421),
  (2,23461703336496719140483553681190653775644680508729640)]

/-- The largest denominator among all admissible eight-term tuples is target. -/
theorem exactMaximum :
    (∀ ts, Admissible ts → ∀ e ∈ ts, e.2 ≤ target) ∧
    (∃ ts, Admissible ts ∧ ∃ e ∈ ts, e.2 = target) := by
  refine ⟨fun _ h _ he => upper h he, witness, ?_, (2,target), by decide, rfl⟩
  refine ⟨?_, by decide, target, by decide, ?_, by decide⟩
  · decide
  · decide

#print axioms exactMaximum
end A398550

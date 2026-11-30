import Statements.RedrawRuntimeLabels
import Proofs.BPMRuntimeSlack
import Proofs.MatchingCost

namespace RestlessMatchings.RedrawRuntime.Labels
open Planning BPM BPMRuntime Prediction MatchingCost BiasPerturbation

private theorem copied {w} (a : Word w) : copyWord a=(a,3*w+1) := by
  induction a with
  | nil => rfl
  | cons b bs ih => simp [copyWord,ih,Nat.mul_add]

theorem saturateSucc_spec {w} (old : Word w) :
    (saturateSucc old).1.value=min (old.value+1) (2^w-1) ∧ (saturateSucc old).2 ≤ 15*w+4 := by
  let inc := Word.ripple old (Word.zero w) true
  obtain ⟨sum,cost⟩ := Word.ripple_spec old (Word.zero w) true
  change inc.1.value+2^w*inc.2.1.toNat=old.value+(Word.zero w).value+1 at sum
  change inc.2.2=10*w+1 at cost
  rw [Word.zero_value,Nat.add_zero] at sum
  have a := word_bound old
  have b := word_bound inc.1
  have pos : 0 < 2^w := by positivity
  change (copyWord (if inc.2.1 then old else inc.1)).1.value = _ ∧
    inc.2.2+(copyWord (if inc.2.1 then old else inc.1)).2+2*w+2 ≤ _
  rw [copied]
  cases h : inc.2.1 <;> simp [h] at sum ⊢ <;> omega

private theorem sameKey (a b : Edge) :
    ((equalBits a.1 b.1).1 && (equalBits a.2 b.2).1) = decide (a=b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,(equalBits_spec _ _).1,decide_eq_true_eq,Prod.ext_iff]

theorem lookupCost {α} (key : Edge) (table : List (Edge × α)) (w : ℕ)
    (l : key.1.length ≤ w) (r : key.2.length ≤ w) :
    (rowLookup key table).2 ≤ 1+(2*w+4)*table.length := by
  induction table with
  | nil => simp [rowLookup]
  | cons pair tail ih =>
    obtain ⟨k,v⟩ := pair
    have a := (equalBits_spec key.1 k.1).2
    have b := (equalBits_spec key.2 k.2).2
    simp only [rowLookup,List.length_cons,Nat.mul_add,Nat.mul_one]
    split <;> omega

theorem lookupSome {α} (key : Edge) (table : List (Edge × α)) :
    (rowLookup key table).1.isSome=true ↔ key∈table.map Prod.fst := by
  induction table with
  | nil => simp [rowLookup]
  | cons pair tail ih =>
    obtain ⟨k,v⟩ := pair
    by_cases eq : key=k <;> simp [rowLookup,sameKey,eq,ih]

theorem lookupMember {α} (key : Edge) (a : α) (table : List (Edge × α))
    (distinct : (table.map Prod.fst).Nodup) (h : (key,a)∈table) :
    (rowLookup key table).1=some a := by
  induction table with
  | nil => simp at h
  | cons pair tail ih =>
    obtain ⟨k,v⟩ := pair
    simp only [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp h with eq | hh
    · cases eq; simp [rowLookup,sameKey]
    · have ne : key≠k := by
        intro eq; subst k; exact distinct.1 (List.mem_map.mpr ⟨_,hh,rfl⟩)
      simp [rowLookup,sameKey,ne,ih distinct.2 hh]

private theorem next_inside {E} [DecidableEq E] {s : E → ℕ} {w : ℕ}
    (key : E → Edge) (code : ∀ e, Fin (s e) → Word w)
    (z : BPM.Labels (fun e => Fin (s e))) (ls : List E) (obs : Observations _ ls) (e : E) (sel : e∈ls) :
    ∃ x, (key e,code e x)∈observations key code ls obs ∧
      nextLabel (aged z) (fun _ y => (y,0)) ls obs e=(x,0) := by
  induction ls with
  | nil => simp at sel
  | cons a tail ih =>
    obtain ⟨x,xs⟩ := obs
    by_cases k : e=a
    · subst a; exact ⟨x,List.mem_cons_self,by simp [nextLabel]⟩
    · obtain ⟨v,mem,actual⟩ := ih xs (List.mem_cons.mp sel |>.resolve_left k)
      exact ⟨v,List.mem_cons_of_mem _ mem,by simpa [nextLabel,Function.update_of_ne k] using actual⟩

private theorem next_outside {E} [DecidableEq E] {s : E → ℕ} (z : BPM.Labels (fun e => Fin (s e)))
    (ls : List E) (obs : Observations _ ls) (e : E) (notIn : e∉ls) :
    nextLabel (aged z) (fun _ y => (y,0)) ls obs e=(aged z) e := by
  induction ls with
  | nil => rfl
  | cons a tail ih =>
    obtain ⟨x,xs⟩ := obs
    simp only [List.mem_cons,not_or] at notIn
    simpa [nextLabel,Function.update_of_ne notIn.1] using ih xs notIn.2

private theorem listCost {w} (one : Word w) (design : List (Edge × Unit))
    (feedback : List (Edge × Word w)) (inputs : List (SlotInput w))
    (width : ∀ i ∈ inputs, i.edge.1.length ≤ w ∧ i.edge.2.length ≤ w) :
    (refreshRows one design feedback inputs).1=(inputs.map (fun a => (refreshOne one design feedback a).1)) ∧
    (refreshRows one design feedback inputs).2 ≤ 1+inputs.length*(22*w+20+(2*w+4)*(design.length+feedback.length)) := by
  induction inputs with
  | nil => simp [refreshRows]
  | cons a tail ih =>
    obtain ⟨l,r⟩ := width a List.mem_cons_self
    obtain ⟨rest,clock⟩ := ih (fun i hi => width i (List.mem_cons_of_mem _ hi))
    have d := lookupCost a.edge design w l r
    have f := lookupCost a.edge feedback w l r
    have cap := (saturateSucc_spec a.age).2
    let per := 22*w+20+(2*w+4)*(design.length+feedback.length)
    let seen := if (rowLookup a.edge design).1.isSome then rowLookup a.edge feedback else (none,0)
    have data : seen.2 ≤ 1+(2*w+4)*feedback.length := by dsimp only [seen]; split <;> omega
    have newCost : (if seen.1.isSome then copyWord one else saturateSucc a.age).2 ≤ 15*w+4 := by
      split <;> (try simp only [copied]) <;> omega
    have head : (refreshOne one design feedback a).2+2 ≤ per := by
      change (rowLookup a.edge design).2+seen.2+(copyWord _).2+
        (if seen.1.isSome then copyWord one else saturateSucc a.age).2+_+_+5+2 ≤ _
      rw [copied]
      dsimp only [per]
      rw [Nat.mul_add]
      omega
    constructor
    · simp only [refreshRows,rest,List.map_cons]
    · change (refreshOne one design feedback a).2+(refreshRows one design feedback tail).2+2 ≤ 
        1+(tail.length+1)*per
      change (refreshRows one design feedback tail).2 ≤ 1+tail.length*per at clock
      rw [Nat.add_mul,Nat.one_mul]; omega

/-- The input feedback table may be in arbitrary order and include all
    filler observations. Only designated keys change their stored state. -/
theorem refreshAfter {E : Type} [DecidableEq E] {s : E → ℕ} {w : ℕ} (one : Word w)
    (unit : one.value=1) (key : E → Edge) (unique : Function.Injective key)
    (code : ∀ e, Fin (s e) → Word w) (enc : ∀ e x, (code e x).value=x.val)
    (z : BPM.Labels (fun e => Fin (s e))) (input : E → SlotInput w) (current : Represents key z input)
    (M : Finset E) (obs : Observations (fun e => Fin (s e)) M.toList)
    (design : List Edge) (selected : design.toFinset=M.image key)
    (feedback : List (Edge × Word w)) (distinct : (feedback.map Prod.fst).Nodup)
    (includeObs : ∀ x∈observations key code M.toList obs, x∈feedback) (order : List E) :
    let rows := fun e => (refreshOne one (packDesign design) feedback (input e)).1
    Represents key (after z M obs) rows ∧
      (updateLabels one design feedback (order.map input)).1=order.map rows ∧
      (updateLabels one design feedback (order.map input)).2 ≤ registerBound w order.length design.length feedback.length := by
  intro rows
  have words (e : E) : (input e).edge.1.length ≤ w ∧ (input e).edge.2.length ≤ w := by
    rw [(current e).2.2.1]; exact (current e).2.2.2
  have run := listCost one (packDesign design) feedback (order.map input) (fun _ hi => by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hi; exact words e)
  refine ⟨?_,by simpa [updateLabels,rows,List.map_map,Function.comp_def] using run.1,?_⟩
  · intro e
    obtain ⟨id,ag,ke,kl,kr⟩ := current e
    have designated : (rowLookup (input e).edge (packDesign design)).1.isSome=true ↔ e∈M := by
      rw [lookupSome,ke]
      simp [packDesign,List.map_map,Function.comp_def,← List.mem_toFinset,selected,unique.eq_iff]
    have ed : (rows e).edge=key e := ke
    by_cases chosen : e∈M
    · obtain ⟨v,present,real⟩ := next_inside key code z M.toList obs e (Finset.mem_toList.mpr chosen)
      have found := lookupMember _ _ _ distinct (includeObs _ present)
      change after z M obs e=(v,0) at real
      have sel := designated.mpr chosen
      rw [ke] at sel
      have bound := word_bound one
      rw [unit] at bound
      have cap : min (0+1) (2^w-1)=1 := by omega
      refine ⟨?_,?_,ed,kl,kr⟩ <;>
        simp only [rows,refreshOne,ke,sel,if_true,found,Option.getD_some,Option.isSome_some,
          copied,BPM.age,real,enc,unit,cap]
    · have unseen := next_outside z M.toList obs e (by simpa using chosen)
      change after z M obs e=aged z e at unseen
      have no : (rowLookup (input e).edge (packDesign design)).1.isSome=false :=
        Bool.eq_false_iff.mpr (fun h => chosen (designated.mp h))
      have ageEq : min ((min (BPM.age z e) (2^w-1))+1) (2^w-1)=min (((z e).2+1)+1) (2^w-1) := by
        dsimp only [BPM.age]; omega
      refine ⟨?_,?_,ed,kl,kr⟩ <;>
        simp only [rows,refreshOne,no,Bool.false_eq_true,if_false,Option.getD_none,Option.isSome_none,
          copied,BPM.age,unseen,aged,id,(saturateSucc_spec _).1,ag] <;> exact ageEq
  · have clock := run.2
    change (refreshRows one (packDesign design) feedback (order.map input)).2+design.length+1 ≤ _
    change _ ≤ 2+design.length+order.length*(22*w+20+(2*w+4)*(design.length+feedback.length))
    rw [List.length_map,show (packDesign design).length=design.length by simp [packDesign]] at clock
    omega

theorem registerCostPolynomial {w edges ds obs x : ℕ} (width count : Polynomial ℕ)
    (hw : w ≤ width.eval x) (he : edges ≤ count.eval x) (hd : ds ≤ count.eval x)
    (ho : obs ≤ count.eval x) :
    registerBound w edges ds obs ≤ (registerPolynomial width count).eval x := by
  simp only [registerBound,registerPolynomial,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_ofNat]
  gcongr

private theorem applySingleton {E α : Type} [DecidableEq E] {s : E → ℕ} (e : E) (x : Fin (s e))
    (f : (ls : List E) → Observations (fun e => Fin (s e)) ls → α) :
    f ({e} : Finset E).toList (singletonObservation e x)=f [e] (x,()) := by
  have gen (ls : List E) (eq : ls=[e]) :
      f ls (cast (congrArg (Observations (fun a => Fin (s a))) eq.symm) (x,()))=f [e] (x,()) := by
    subst ls; rfl
  exact gen _ (Finset.toList_singleton e)

private theorem singletonAfter {m n : ℕ} {s : MainRegret.Edge m n → ℕ}
    (z : BPM.Labels (fun e => Fin (s e))) (e : MainRegret.Edge m n) (x : Fin (s e)) :
    after z {e} (singletonObservation e x)=RedrawRegret.newInitLabels z e x := by
  exact applySingleton e x (nextLabel (aged z) (fun _ y => (y,0)))

/-- The same register writer serves the clearing phase with a singleton
    designation, even when the executed assignment also yields filler feedback. -/
theorem refreshClearing {m n : ℕ} {s : MainRegret.Edge m n → ℕ} {w : ℕ}
    (one : Word w) (unit : one.value=1) (key : MainRegret.Edge m n → Edge)
    (unique : Function.Injective key) (code : ∀ e, Fin (s e) → Word w)
    (enc : ∀ e x, (code e x).value=x.val) (z : BPM.Labels (fun e => Fin (s e)))
    (input : MainRegret.Edge m n → SlotInput w) (current : Represents key z input)
    (e : MainRegret.Edge m n) (v : Fin (s e)) (feedback : List (Edge × Word w))
    (distinct : (feedback.map Prod.fst).Nodup) (present : (key e,code e v)∈feedback)
    (order : List (MainRegret.Edge m n)) :
    let rows := fun j => (refreshOne one (packDesign [key e]) feedback (input j)).1
    Represents key (RedrawRegret.newInitLabels z e v) rows ∧
      (updateLabels one [key e] feedback (order.map input)).1=order.map rows ∧
      (updateLabels one [key e] feedback (order.map input)).2 ≤ registerBound w order.length 1 feedback.length := by
  have inc : ∀ x∈observations key code ({e} : Finset _).toList (singletonObservation e v), x∈feedback := by
    intro k
    rw [applySingleton e v (observations key code)]
    simpa [observations] using (show k=(key e,code e v) → k∈feedback by rintro rfl; exact present)
  have checked := refreshAfter one unit key unique code enc z input current {e} (singletonObservation e v)
    [key e] (by simp) feedback distinct inc order
  simpa only [singletonAfter,List.length_cons,List.length_nil] using checked

#print axioms refreshAfter
#print axioms refreshClearing
#print axioms registerCostPolynomial
end RestlessMatchings.RedrawRuntime.Labels

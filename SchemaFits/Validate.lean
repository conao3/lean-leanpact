import SchemaFits.Basic

/-!
# Executable validator

`validate` decides `Accepts` by structural recursion on `Schema`. Its agreement
with the specification (`validate_iff`) is proved once and then used by `check`
to certify counterexamples.
-/

namespace SchemaFits

/-- Executable check for a lower numeric bound. -/
def lowerB : Option Bound → Rat → Bool
  | none, _ => true
  | some b, q => if b.excl then decide (b.val < q) else decide (b.val ≤ q)

/-- Executable check for an upper numeric bound. -/
def upperB : Option Bound → Rat → Bool
  | none, _ => true
  | some b, q => if b.excl then decide (q < b.val) else decide (q ≤ b.val)

/-- Executable check for optional length bounds. -/
def lenB (lo hi : Option Nat) (n : Nat) : Bool :=
  (match lo with | none => true | some m => decide (m ≤ n)) &&
  (match hi with | none => true | some m => decide (n ≤ m))

/-- Executable check for `multipleOf` using exact rational division. -/
def multipleOfB : Option Rat → Rat → Bool
  | none, _ => true
  | some m, q => decide (0 < m) && decide ((q / m).den = 1)

/-- Whether a primitive matches a JSON value. -/
def Prim.matches : Prim → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | _, _ => false

/-- Executable check for primitive `enum`. -/
def enumB : Option (List Prim) → JVal → Bool
  | none, _ => true
  | some es, v => es.any (·.matches v)

/-- Executable check for value-level scalar keywords. -/
def scalarB (s : Scalar) (v : JVal) : Bool :=
  s.types.allows v.kind &&
  (match v with
   | .num q => lowerB s.lower q && upperB s.upper q
   | .str t => lenB s.minLength s.maxLength t.length
   | .arr xs => lenB s.minItems s.maxItems xs.length
   | _ => true) &&
  enumB s.enum v

mutual
  /-- Executable JSON Schema value equality. -/
  def JVal.jsonEqB : JVal → JVal → Bool
    | .null, .null => true
    | .bool a, .bool b => a == b
    | .num a, .num b => a == b
    | .str a, .str b => a == b
    | .arr xs, .arr ys => JVal.jsonEqListB xs ys
    | .obj a, .obj b => JVal.jsonEqObjSubB a b && JVal.jsonEqObjSubB b a
    | _, _ => false
  termination_by a b => sizeOf a + sizeOf b

  /-- Executable elementwise JSON equality on arrays. -/
  def JVal.jsonEqListB : List JVal → List JVal → Bool
    | [], [] => true
    | x :: xs, y :: ys => JVal.jsonEqB x y && JVal.jsonEqListB xs ys
    | _, _ => false
  termination_by xs ys => sizeOf xs + sizeOf ys

  /-- Executable subset check for object members under JSON equality. -/
  def JVal.jsonEqObjSubB : List (String × JVal) → List (String × JVal) → Bool
    | [], _ => true
    | (k, x) :: rest, b => JVal.jsonEqObjHasB k x b && JVal.jsonEqObjSubB rest b
  termination_by a b => sizeOf a + sizeOf b

  /-- Executable lookup for a key-value pair under JSON equality. -/
  def JVal.jsonEqObjHasB : String → JVal → List (String × JVal) → Bool
    | _, _, [] => false
    | k, x, (k', y) :: rest => (k == k' && JVal.jsonEqB x y) || JVal.jsonEqObjHasB k x rest
  termination_by _ x b => sizeOf x + sizeOf b
end

/-- Executable check for `uniqueItems`. -/
def allUniqueJsonB : List JVal → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !x.jsonEqB y) && allUniqueJsonB xs

/-- Executable check for `prefixItems` against an array starting at index `idx`. -/
def checkPrefixB (f : Schema → JVal → Bool) : List Schema → List JVal → Bool
  | [], _ => true
  | _, [] => true
  | s :: ss, x :: xs => f s x && checkPrefixB f ss xs

mutual
  /-- Executable validator for a schema. -/
  def validate : Schema → JVal → Bool
    | .atom base mult enumAny pref items uniq cont props req add minP maxP pnames depReq depSch, v =>
      scalarB base v &&
      (match v with | .num q => multipleOfB mult q | _ => true) &&
      (match enumAny with | none => true | some es => es.any (JVal.jsonEqB v)) &&
      (match v with
       | .arr xs =>
         (pref.attach.zipIdx.all fun (⟨s, _h⟩, i) =>
           match xs[i]? with | none => true | some x => validate s x) &&
         (match items with
          | none => true
          | some s => (xs.drop pref.length).all (validate s)) &&
         (if uniq then allUniqueJsonB xs else true) &&
         (match cont with
          | none => true
          | some (cs, lo, hi) => lenB (some lo) hi (xs.countP (validate cs)))
       | _ => true) &&
      (match v with
       | .obj kvs =>
         req.all (fun k => kvs.any (fun p => p.1 == k)) &&
         kvs.all (fun (k, x) =>
           match _h : props.lookup k with
           | some s => validate s x
           | none =>
             match add with
             | some s => validate s x
             | none => true) &&
         lenB minP maxP (kvs.map Prod.fst).eraseDups.length &&
         (match pnames with
          | none => true
          | some ps => kvs.all (fun (k, _) => validate ps (.str k))) &&
         depReq.all (fun (k, rs) =>
           if kvs.any (fun p => p.1 == k) then
             rs.all (fun r => kvs.any (fun p => p.1 == r))
           else true) &&
         depSch.attach.all (fun ⟨(k, ds), _h⟩ =>
           if kvs.any (fun p => p.1 == k) then validate ds (.obj kvs) else true)
       | _ => true)
    | .allOf xs, v => xs.attach.all (fun ⟨s, _h⟩ => validate s v)
    | .anyOf xs, v => xs.attach.any (fun ⟨s, _h⟩ => validate s v)
    | .oneOf xs, v => xs.attach.countP (fun ⟨s, _h⟩ => validate s v) == 1
    | .not s, v => !validate s v
    | .cond ifS thenS elseS, v =>
      if validate ifS v then
        match thenS with | none => true | some t => validate t v
      else
        match elseS with | none => true | some e => validate e v
    | .pattern rx, v =>
      match v with
      | .str t => rx.matchesB t
      | _ => true
    | .patProps pats knownKeys add, v =>
      match v with
      | .obj kvs =>
        kvs.all (fun (k, x) =>
          pats.attach.all (fun ⟨(rx, s), _h⟩ => !rx.matchesB k || validate s x)) &&
        (match add with
         | none => true
         | some a =>
           kvs.all (fun (k, x) =>
             if knownKeys.contains k || pats.any (fun (rx, _) => rx.matchesB k) then true
             else validate a x))
      | _ => true
    | .unevalProps inner u, v =>
      validate inner v &&
      (match v with
       | .obj kvs =>
         kvs.all (fun (k, x) => evalPropB inner v k || validate u x)
       | _ => true)
    | .unevalItems inner u, v =>
      validate inner v &&
      (match v with
       | .arr xs =>
         xs.zipIdx.all (fun (x, i) => evalItemB inner v i || validate u x)
       | _ => true)
  termination_by s _ => sizeOf s
  decreasing_by
    all_goals
      first
      | (have := sizeOf_snd_lt_of_mem (mem_of_lookup_eq_some _h); simp; omega)
      | (have := sizeOf_snd_lt_of_mem _h; simp; omega)
      | (have := sizeOf_lt_of_mem _h; simp; omega)
      | (simp; try omega)

  /-- Executable property-evaluation annotation checker matching `EvalProp`. -/
  def evalPropB : Schema → JVal → String → Bool
    | .atom _ _ _ _ _ _ _ props _ add _ _ _ _ depSch, v, k =>
      (props.lookup k).isSome ||
      add.isSome ||
      (match v with
       | .obj kvs =>
         depSch.attach.any (fun ⟨(dk, ds), _h⟩ =>
           kvs.any (fun p => p.1 == dk) && validate ds v && evalPropB ds v k)
       | _ => false)
    | .allOf xs, v, k => xs.attach.any (fun ⟨s, _h⟩ => validate s v && evalPropB s v k)
    | .anyOf xs, v, k => xs.attach.any (fun ⟨s, _h⟩ => validate s v && evalPropB s v k)
    | .oneOf xs, v, k => xs.attach.any (fun ⟨s, _h⟩ => validate s v && evalPropB s v k)
    | .not _, _, _ => false
    | .cond ifS thenS elseS, v, k =>
      if validate ifS v then
        evalPropB ifS v k ||
        (match thenS with | some t => validate t v && evalPropB t v k | none => false)
      else
        match elseS with | some e => validate e v && evalPropB e v k | none => false
    | .pattern _, _, _ => false
    | .patProps pats _ add, _, k =>
      add.isSome || pats.any (fun (rx, _) => rx.matchesB k)
    | .unevalProps _ _, _, _ => true
    | .unevalItems inner _, v, k => evalPropB inner v k
  termination_by s _ _ => sizeOf s
  decreasing_by
    all_goals
      first
      | (have := sizeOf_snd_lt_of_mem _h; simp; omega)
      | (have := sizeOf_lt_of_mem _h; simp; omega)
      | (simp; try omega)

  /-- Executable item-evaluation annotation checker matching `EvalItem`. -/
  def evalItemB : Schema → JVal → Nat → Bool
    | .atom _ _ _ pref items _ cont _ _ _ _ _ _ _ _, v, i =>
      decide (i < pref.length) ||
      items.isSome ||
      (match cont with
       | some (cs, _, _) =>
         match v with
         | .arr xs =>
           match xs[i]? with
           | some x => validate cs x
           | none => false
         | _ => false
       | none => false)
    | .allOf xs, v, i => xs.attach.any (fun ⟨s, _h⟩ => validate s v && evalItemB s v i)
    | .anyOf xs, v, i => xs.attach.any (fun ⟨s, _h⟩ => validate s v && evalItemB s v i)
    | .oneOf xs, v, i => xs.attach.any (fun ⟨s, _h⟩ => validate s v && evalItemB s v i)
    | .not _, _, _ => false
    | .cond ifS thenS elseS, v, i =>
      if validate ifS v then
        evalItemB ifS v i ||
        (match thenS with | some t => validate t v && evalItemB t v i | none => false)
      else
        match elseS with | some e => validate e v && evalItemB e v i | none => false
    | .pattern _, _, _ => false
    | .patProps _ _ _, _, _ => false
    | .unevalProps inner _, v, i => evalItemB inner v i
    | .unevalItems _ _, _, _ => true
  termination_by s _ _ => sizeOf s
  decreasing_by
    all_goals
      first
      | (have := sizeOf_lt_of_mem _h; simp; omega)
      | (simp; try omega)
end

/-! ## Agreement proofs -/

theorem lowerB_iff (b : Option Bound) (q : Rat) : lowerB b q = true ↔ LowerOk b q := by
  cases b with
  | none => simp [lowerB, LowerOk]
  | some b => cases b.excl <;> simp [lowerB, LowerOk]

theorem upperB_iff (b : Option Bound) (q : Rat) : upperB b q = true ↔ UpperOk b q := by
  cases b with
  | none => simp [upperB, UpperOk]
  | some b => cases b.excl <;> simp [upperB, UpperOk]

theorem lenB_iff (lo hi : Option Nat) (n : Nat) : lenB lo hi n = true ↔ LenOk lo hi n := by
  cases lo <;> cases hi <;> simp [lenB, LenOk]

theorem multipleOfB_iff (mo : Option Rat) (q : Rat) :
    multipleOfB mo q = true ↔ MultipleOfOk mo q := by
  cases mo with
  | none => simp [multipleOfB, MultipleOfOk]
  | some m =>
    simp only [multipleOfB, MultipleOfOk, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hm, hden⟩
      refine ⟨hm, (q / m).num, ?_⟩
      have hqm : q / m = ((q / m).num : Rat) := by
        cases h : q / m with
        | mk' num den hden0 hred =>
          simp only [h] at hden ⊢
          subst hden
          rfl
      have hm0 : m ≠ 0 := by grind
      have hmul : (q / m) * m = q := Rat.div_mul_cancel hm0
      rw [← hqm, hmul]
    · rintro ⟨hm, k, hq⟩
      refine ⟨hm, ?_⟩
      have hm0 : m ≠ 0 := by grind
      have hdiv : q / m = (k : Rat) := by
        rw [hq, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel m hm0, Rat.mul_one]
      rw [hdiv]
      rfl

theorem Prim.matches_iff (p : Prim) (v : JVal) : p.matches v = true ↔ p.toJVal = v := by
  cases p <;> cases v <;> simp [Prim.matches, Prim.toJVal]

theorem enumB_iff (e : Option (List Prim)) (v : JVal) :
    enumB e v = true ↔ ∀ es, e = some es → ∃ p ∈ es, p.toJVal = v := by
  cases e with
  | none => simp [enumB]
  | some es =>
    simp only [enumB, List.any_eq_true, Option.some.injEq, forall_eq']
    constructor
    · rintro ⟨p, hp, hm⟩; exact ⟨p, hp, (Prim.matches_iff p v).1 hm⟩
    · rintro ⟨p, hp, hm⟩; exact ⟨p, hp, (Prim.matches_iff p v).2 hm⟩

theorem scalarB_iff (s : Scalar) (v : JVal) : scalarB s v = true ↔ ScalarAccepts s v := by
  cases v with
  | null => simp [scalarB, ScalarAccepts, enumB_iff]
  | bool b => simp [scalarB, ScalarAccepts, enumB_iff]
  | num q => simp [scalarB, ScalarAccepts, lowerB_iff, upperB_iff, enumB_iff, and_assoc]
  | str t => simp [scalarB, ScalarAccepts, lenB_iff, enumB_iff, and_assoc]
  | arr xs => simp [scalarB, ScalarAccepts, lenB_iff, enumB_iff, and_assoc]
  | obj kvs => simp [scalarB, ScalarAccepts, enumB_iff]

mutual
  theorem jsonEqB_iff (a b : JVal) : a.jsonEqB b = true ↔ a.jsonEq b := by
    cases a <;> cases b <;>
      simp [JVal.jsonEqB, JVal.jsonEq]
    · exact jsonEqListB_iff _ _
    · exact ⟨fun ⟨h1, h2⟩ => ⟨(jsonEqObjSubB_iff _ _).1 h1, (jsonEqObjSubB_iff _ _).1 h2⟩,
             fun ⟨h1, h2⟩ => ⟨(jsonEqObjSubB_iff _ _).2 h1, (jsonEqObjSubB_iff _ _).2 h2⟩⟩
  termination_by sizeOf a + sizeOf b

  theorem jsonEqListB_iff (xs ys : List JVal) :
      JVal.jsonEqListB xs ys = true ↔ JVal.jsonEqList xs ys := by
    cases xs <;> cases ys <;> simp [JVal.jsonEqListB, JVal.jsonEqList]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(jsonEqB_iff _ _).1 h1, (jsonEqListB_iff _ _).1 h2⟩,
           fun ⟨h1, h2⟩ => ⟨(jsonEqB_iff _ _).2 h1, (jsonEqListB_iff _ _).2 h2⟩⟩
  termination_by sizeOf xs + sizeOf ys

  theorem jsonEqObjSubB_iff (a b : List (String × JVal)) :
      JVal.jsonEqObjSubB a b = true ↔ JVal.jsonEqObjSub a b := by
    cases a with
    | nil => simp [JVal.jsonEqObjSubB, JVal.jsonEqObjSub]
    | cons p rest =>
      cases p with
      | mk k x =>
        simp only [JVal.jsonEqObjSubB, JVal.jsonEqObjSub, Bool.and_eq_true]
        exact ⟨fun ⟨h1, h2⟩ => ⟨(jsonEqObjHasB_iff k x b).1 h1, (jsonEqObjSubB_iff rest b).1 h2⟩,
               fun ⟨h1, h2⟩ => ⟨(jsonEqObjHasB_iff k x b).2 h1, (jsonEqObjSubB_iff rest b).2 h2⟩⟩
  termination_by sizeOf a + sizeOf b

  theorem jsonEqObjHasB_iff (k : String) (x : JVal) (b : List (String × JVal)) :
      JVal.jsonEqObjHasB k x b = true ↔ JVal.jsonEqObjHas k x b := by
    cases b with
    | nil => simp [JVal.jsonEqObjHasB, JVal.jsonEqObjHas]
    | cons p rest =>
      cases p with
      | mk k' y =>
        simp only [JVal.jsonEqObjHasB, JVal.jsonEqObjHas, Bool.or_eq_true, Bool.and_eq_true,
          beq_iff_eq]
        constructor
        · rintro (⟨h1, h2⟩ | h3)
          · exact Or.inl ⟨h1, (jsonEqB_iff x y).1 h2⟩
          · exact Or.inr ((jsonEqObjHasB_iff k x rest).1 h3)
        · rintro (⟨h1, h2⟩ | h3)
          · exact Or.inl ⟨h1, (jsonEqB_iff x y).2 h2⟩
          · exact Or.inr ((jsonEqObjHasB_iff k x rest).2 h3)
  termination_by sizeOf x + sizeOf b
end

theorem allUniqueJsonB_iff (xs : List JVal) :
    allUniqueJsonB xs = true ↔ AllUniqueJson xs := by
  induction xs with
  | nil => simp [allUniqueJsonB, AllUniqueJson]
  | cons x rest ih =>
    simp only [allUniqueJsonB, AllUniqueJson, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true']
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun y hy heq => ?_, ih.1 h2⟩
      have := (jsonEqB_iff x y).2 heq
      rw [h1 y hy] at this
      cases this
    · rintro ⟨h1, h2⟩
      refine ⟨fun y hy => ?_, ih.2 h2⟩
      cases hb : x.jsonEqB y
      · rfl
      · exact False.elim (h1 y hy ((jsonEqB_iff x y).1 hb))

theorem countP_eq_iff_countSat {α : Type} (f : α → Bool) (xs : List α) (n : Nat) :
    xs.countP f = n ↔ CountSat (fun x => f x = true) xs n := by
  induction xs generalizing n with
  | nil =>
    simp only [List.countP_nil]
    constructor
    · intro h; subst h; exact CountSat.nil
    · intro h; cases h; rfl
  | cons x rest ih =>
    simp only [List.countP_cons]
    cases hx : f x with
    | true =>
      simp only [ite_true]
      constructor
      · intro h
        cases n with
        | zero => omega
        | succ m => exact CountSat.cons_yes hx ((ih m).1 (by omega))
      · intro h
        cases h with
        | cons_yes _ hrest => have := (ih _).2 hrest; omega
        | cons_no hno _ => exact False.elim (hno hx)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      constructor
      · intro h
        exact CountSat.cons_no (by simp [hx]) ((ih n).1 h)
      · intro h
        cases h with
        | cons_yes hyes _ => simp [hx] at hyes
        | cons_no _ hrest => exact (ih n).2 hrest

theorem countSat_iff_congr {α : Type} {P Q : α → Prop} {xs : List α} {n : Nat}
    (h : ∀ x ∈ xs, P x ↔ Q x) : CountSat P xs n ↔ CountSat Q xs n := by
  induction xs generalizing n with
  | nil =>
    constructor <;> intro hc <;> cases hc <;> exact CountSat.nil
  | cons x rest ih =>
    have hx := h x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ rest, P y ↔ Q y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    constructor
    · intro hc
      cases hc with
      | cons_yes hp hr => exact CountSat.cons_yes (hx.1 hp) ((ih hrest).1 hr)
      | cons_no hnp hr => exact CountSat.cons_no (fun hq => hnp (hx.2 hq)) ((ih hrest).1 hr)
    · intro hc
      cases hc with
      | cons_yes hq hr => exact CountSat.cons_yes (hx.2 hq) ((ih hrest).2 hr)
      | cons_no hnq hr => exact CountSat.cons_no (fun hp => hnq (hx.1 hp)) ((ih hrest).2 hr)

private theorem validate_eval_iff_aux (fuel : Nat) :
    ∀ (s : Schema), sizeOf s ≤ fuel →
      (∀ v, validate s v = true ↔ Accepts s v) ∧
      (∀ v k, evalPropB s v k = true ↔ EvalProp s v k) ∧
      (∀ v i, evalItemB s v i = true ↔ EvalItem s v i) := by
  induction fuel with
  | zero =>
    intro s hle
    cases s <;> simp at hle
  | succ fuel ihAll =>
    have ih : ∀ s' v, sizeOf s' ≤ fuel → (validate s' v = true ↔ Accepts s' v) :=
      fun s' v h => (ihAll s' h).1 v
    have ihP : ∀ s' v k, sizeOf s' ≤ fuel → (evalPropB s' v k = true ↔ EvalProp s' v k) :=
      fun s' v k h => (ihAll s' h).2.1 v k
    have ihI : ∀ s' v i, sizeOf s' ≤ fuel → (evalItemB s' v i = true ↔ EvalItem s' v i) :=
      fun s' v i h => (ihAll s' h).2.2 v i
    intro s hle
    refine ⟨?_, ?_, ?_⟩
    case refine_1 =>
      intro v
      cases s with
    | unevalProps inner u =>
      have hin : sizeOf inner ≤ fuel := by simp at hle; omega
      have hu : sizeOf u ≤ fuel := by simp at hle; omega
      cases v with
      | obj kvs =>
        rw [validate.eq_def, Accepts]
        simp only [Bool.and_eq_true, ih inner (.obj kvs) hin, List.all_eq_true, Bool.or_eq_true,
          Prod.forall, ihP inner (.obj kvs) _ hin, ih u _ hu]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun kvs' hkv k x hkx hne => ?_⟩
          cases hkv
          rcases h2 k x hkx with hep | hux
          · exact False.elim (hne hep)
          · exact hux
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun k x hkx => ?_⟩
          by_cases hep : EvalProp inner (.obj kvs) k
          · exact Or.inl hep
          · exact Or.inr (h2 kvs rfl k x hkx hep)
      | null | bool _ | num _ | str _ | arr _ =>
        rw [validate.eq_def, Accepts]
        simp [ih inner _ hin]
    | unevalItems inner u =>
      have hin : sizeOf inner ≤ fuel := by simp at hle; omega
      have hu : sizeOf u ≤ fuel := by simp at hle; omega
      cases v with
      | arr xs =>
        rw [validate.eq_def, Accepts]
        simp only [Bool.and_eq_true, ih inner (.arr xs) hin, List.all_eq_true, Bool.or_eq_true,
          Prod.forall]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun xs' hxs i x hxi hne => ?_⟩
          cases hxs
          have hmem : (x, i) ∈ xs.zipIdx := by
            rw [List.mem_zipIdx_iff_getElem?]
            simp [hxi]
          rcases h2 x i hmem with hei | hux
          · exact False.elim (hne ((ihI inner (.arr xs) i hin).1 hei))
          · exact (ih u x hu).1 hux
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun x i hmem => ?_⟩
          rw [List.mem_zipIdx_iff_getElem?] at hmem
          have hxi : xs[i]? = some x := by simpa using hmem
          by_cases hei : EvalItem inner (.arr xs) i
          · exact Or.inl ((ihI inner (.arr xs) i hin).2 hei)
          · exact Or.inr ((ih u x hu).2 (h2 xs rfl i x hxi hei))
      | null | bool _ | num _ | str _ | obj _ =>
        rw [validate.eq_def, Accepts]
        simp [ih inner _ hin]
    | allOf xs =>
      simp only [validate, Accepts, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall]
      constructor
      · intro h s hs
        have hsz : sizeOf s ≤ fuel := by have := sizeOf_lt_of_mem hs; simp at hle; omega
        exact (ih s v hsz).1 (h s hs)
      · intro h s hs
        have hsz : sizeOf s ≤ fuel := by have := sizeOf_lt_of_mem hs; simp at hle; omega
        exact (ih s v hsz).2 (h s hs)
    | anyOf xs =>
      simp only [validate, Accepts, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨s, hs, hv⟩
        have hsz : sizeOf s ≤ fuel := by have := sizeOf_lt_of_mem hs; simp at hle; omega
        exact ⟨s, hs, (ih s v hsz).1 hv⟩
      · rintro ⟨s, hs, hv⟩
        have hsz : sizeOf s ≤ fuel := by have := sizeOf_lt_of_mem hs; simp at hle; omega
        exact ⟨s, hs, (ih s v hsz).2 hv⟩
    | oneOf xs =>
      simp only [validate, Accepts, beq_iff_eq]
      rw [countP_eq_iff_countSat]
      apply countSat_iff_congr
      intro ⟨s, hs⟩ _
      have hsz : sizeOf s ≤ fuel := by have := sizeOf_lt_of_mem hs; simp at hle; omega
      exact ih s v hsz
    | not s' =>
      have hsz : sizeOf s' ≤ fuel := by simp at hle; omega
      simp only [validate, Accepts, Bool.not_eq_true']
      rw [← ih s' v hsz]
      cases validate s' v <;> simp
    | cond ifS thenS elseS =>
      have hif : sizeOf ifS ≤ fuel := by simp at hle; omega
      rw [validate.eq_def, Accepts]
      cases hv : validate ifS v with
      | true =>
        have hifA : Accepts ifS v := (ih ifS v hif).1 hv
        simp only [hv, ite_true]
        cases thenS with
        | none =>
          exact ⟨fun _ => ⟨fun _ _ h => (by cases h), fun hn => False.elim (hn hifA)⟩, fun _ => rfl⟩
        | some t =>
          have ht : sizeOf t ≤ fuel := by simp at hle; omega
          rw [ih t v ht]
          exact ⟨fun htv => ⟨fun _ t' heq => by cases heq; exact htv, fun hn => False.elim (hn hifA)⟩,
                 fun ⟨h1, _⟩ => h1 hifA t rfl⟩
      | false =>
        have hifN : ¬ Accepts ifS v := fun h => by rw [(ih ifS v hif).2 h] at hv; cases hv
        simp only [hv, Bool.false_eq_true, ite_false]
        cases elseS with
        | none =>
          exact ⟨fun _ => ⟨fun h => False.elim (hifN h), fun _ _ h => by cases h⟩, fun _ => rfl⟩
        | some e =>
          have he : sizeOf e ≤ fuel := by simp at hle; omega
          rw [ih e v he]
          exact ⟨fun hev => ⟨fun h => False.elim (hifN h), fun _ e' heq => by cases heq; exact hev⟩,
                 fun ⟨_, h2⟩ => h2 hifN e rfl⟩
    | pattern rx =>
      rw [validate.eq_def, Accepts]
      cases v with
      | str t =>
        simp only [Regex.matchesB_iff]
        exact ⟨fun h t' ht => by cases ht; exact h, fun h => h t rfl⟩
      | _ =>
        simp
    | patProps pats knownKeys add =>
      rw [validate.eq_def, Accepts]
      cases v with
      | obj kvs =>
        simp only [Bool.and_eq_true]
        constructor
        · rintro ⟨hp, ha⟩ kvs' hkv
          cases hkv
          constructor
          · intro k x hkx rx s hmem hmatch
            rw [List.all_eq_true] at hp
            have hkv' := hp (k, x) hkx
            rw [List.all_eq_true] at hkv'
            have hs := hkv' ⟨(rx, s), hmem⟩ (List.mem_attach _ _)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hs
            have hmb : rx.matchesB k = true := (Regex.matchesB_iff rx k).2 hmatch
            rcases hs with hno | hval
            · rw [hmb] at hno; cases hno
            · have hsz : sizeOf s ≤ fuel := by have := sizeOf_snd_lt_of_mem hmem; simp at hle; omega
              exact (ih s x hsz).1 hval
          · intro k x hkx hnotk hnomatch a hadd
            rw [hadd] at ha
            rw [List.all_eq_true] at ha
            have hka := ha (k, x) hkx
            dsimp only at hka
            have hck : knownKeys.contains k = false := by
              cases hc : knownKeys.contains k with
              | false => rfl
              | true => exact False.elim (hnotk (List.contains_iff_mem.1 hc))
            have hcp : pats.any (fun (rx, _) => rx.matchesB k) = false := by
              cases hpa : pats.any (fun (rx, _) => rx.matchesB k) with
              | false => rfl
              | true =>
                rw [List.any_eq_true] at hpa
                obtain ⟨⟨rx, s⟩, hmem, hm⟩ := hpa
                exact False.elim (hnomatch rx s hmem ((Regex.matchesB_iff rx k).1 hm))
            rw [hck, hcp] at hka
            simp only [Bool.false_or, Bool.false_eq_true, ite_false] at hka
            have hsz : sizeOf a ≤ fuel := by subst hadd; simp at hle; omega
            exact (ih a x hsz).1 hka
        · intro hall
          obtain ⟨hp, ha⟩ := hall kvs rfl
          constructor
          · rw [List.all_eq_true]
            intro ⟨k, x⟩ hkx
            rw [List.all_eq_true]
            intro ⟨⟨rx, s⟩, hmem⟩ _
            dsimp only
            cases hm : rx.matchesB k with
            | false => rfl
            | true =>
              simp only [Bool.not_true, Bool.false_or]
              have hsz : sizeOf s ≤ fuel := by have := sizeOf_snd_lt_of_mem hmem; simp at hle; omega
              exact (ih s x hsz).2 (hp k x hkx rx s hmem ((Regex.matchesB_iff rx k).1 hm))
          · cases hadd : add with
            | none => rfl
            | some a =>
              rw [List.all_eq_true]
              intro ⟨k, x⟩ hkx
              dsimp only
              cases hskip : (knownKeys.contains k || pats.any (fun (rx, _) => rx.matchesB k)) with
              | true => rfl
              | false =>
                simp only [Bool.false_eq_true, ite_false]
                simp only [Bool.or_eq_false_iff] at hskip
                have hnotk : k ∉ knownKeys := fun hm => by
                  have := List.contains_iff_mem.2 hm; rw [hskip.1] at this; cases this
                have hnomatch : ∀ rx s, (rx, s) ∈ pats → ¬ rx.Matches k.toList := by
                  intro rx s hmem hmatch
                  have : pats.any (fun (rx, _) => rx.matchesB k) = true :=
                    List.any_eq_true.2 ⟨(rx, s), hmem, (Regex.matchesB_iff rx k).2 hmatch⟩
                  rw [hskip.2] at this; cases this
                have hsz : sizeOf a ≤ fuel := by subst hadd; simp at hle; omega
                exact (ih a x hsz).2 (ha k x hkx hnotk hnomatch a hadd)
      | _ =>
        simp
    | atom base mult enumAny pref items uniq cont props req add minP maxP pnames depReq depSch =>
      rw [validate.eq_def, Accepts]
      simp only [Bool.and_eq_true, and_assoc]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨(scalarB_iff base v).1 h1, ?_, ?_, ?_, ?_⟩
        · intro q hq; subst hq; exact (multipleOfB_iff mult q).1 h2
        · intro es hes; rw [hes] at h3
          rw [List.any_eq_true] at h3
          obtain ⟨e, he, heq⟩ := h3
          exact ⟨e, he, (jsonEqB_iff v e).1 heq⟩
        · intro xs hxs; subst hxs
          simp only [Bool.and_eq_true] at h4
          obtain ⟨⟨⟨h4a, h4b⟩, h4c⟩, h4d⟩ := h4
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro i s hs x hx
            rw [List.all_eq_true] at h4a
            have hsz : sizeOf s ≤ fuel := by
              have := sizeOf_lt_of_mem (List.mem_of_getElem? hs); simp at hle; omega
            have hmem : (⟨s, List.mem_of_getElem? hs⟩, i) ∈ pref.attach.zipIdx := by
              rw [List.mem_zipIdx_iff_getElem?]
              simp [List.getElem?_attach, hs]
            have hv := h4a _ hmem
            simp [hx] at hv
            exact (ih s x hsz).1 hv
          · intro s hs i x hi hx
            rw [hs] at h4b
            rw [List.all_eq_true] at h4b
            have hsz : sizeOf s ≤ fuel := by subst hs; simp at hle; omega
            have hmem : x ∈ xs.drop pref.length := by
              rw [List.mem_iff_getElem?]
              refine ⟨i - pref.length, ?_⟩
              rw [List.getElem?_drop]
              have : pref.length + (i - pref.length) = i := by omega
              rw [this]; exact hx
            exact (ih s x hsz).1 (h4b x hmem)
          · intro hu; rw [hu] at h4c; simp at h4c; exact (allUniqueJsonB_iff xs).1 h4c
          · intro cs lo hi hc; rw [hc] at h4d
            have hsz : sizeOf cs ≤ fuel := by subst hc; simp at hle; omega
            refine ⟨xs.countP (validate cs), ?_, (lenB_iff (some lo) hi _).1 h4d⟩
            have hcnt := (countP_eq_iff_countSat (validate cs) xs (xs.countP (validate cs))).1 rfl
            exact (countSat_iff_congr fun x _ => ih cs x hsz).1 hcnt
        · intro kvs hkvs; subst hkvs
          simp only [Bool.and_eq_true] at h5
          obtain ⟨⟨⟨⟨⟨h5a, h5b⟩, h5c⟩, h5d⟩, h5e⟩, h5f⟩ := h5
          refine ⟨?_, ?_, ?_, (lenB_iff minP maxP _).1 h5c, ?_, ?_, ?_⟩
          · intro k hk
            rw [List.all_eq_true] at h5a
            have := h5a k hk
            rw [List.any_eq_true] at this
            obtain ⟨⟨k', x⟩, hx, heq⟩ := this
            have hk' : k' = k := beq_iff_eq.1 heq
            subst hk'; exact ⟨x, hx⟩
          · intro k x hkx s hs
            rw [List.all_eq_true] at h5b
            have hv := h5b (k, x) hkx
            dsimp only at hv
            split at hv
            · rename_i s' hs'
              rw [hs] at hs'; cases hs'
              have hsz : sizeOf s ≤ fuel := by
                have := sizeOf_snd_lt_of_mem (mem_of_lookup_eq_some hs); simp at hle; omega
              exact (ih s x hsz).1 hv
            · rename_i hnone; rw [hs] at hnone; cases hnone
          · intro k x hkx hnone s hs
            rw [List.all_eq_true] at h5b
            have hv := h5b (k, x) hkx
            dsimp only at hv
            split at hv
            · rename_i _ hs'; rw [hnone] at hs'; cases hs'
            · rw [hs] at hv
              have hsz : sizeOf s ≤ fuel := by subst hs; simp at hle; omega
              exact (ih s x hsz).1 hv
          · intro ps hps k x hkx
            rw [hps] at h5d
            rw [List.all_eq_true] at h5d
            have hsz : sizeOf ps ≤ fuel := by subst hps; simp at hle; omega
            exact (ih ps (.str k) hsz).1 (h5d (k, x) hkx)
          · intro k rs hmem ⟨x, hx⟩ r hr
            rw [List.all_eq_true] at h5e
            have hv := h5e (k, rs) hmem
            have hany : kvs.any (fun p => p.1 == k) = true := by
              rw [List.any_eq_true]; exact ⟨(k, x), hx, beq_self_eq_true k⟩
            simp [hany, List.all_eq_true, List.any_eq_true] at hv
            exact hv r hr
          · intro k ds hmem ⟨x, hx⟩
            rw [List.all_eq_true] at h5f
            have hv := h5f ⟨(k, ds), hmem⟩ (List.mem_attach _ _)
            have hany : kvs.any (fun p => p.1 == k) = true := by
              rw [List.any_eq_true]; exact ⟨(k, x), hx, beq_self_eq_true k⟩
            simp [hany] at hv
            have hsz : sizeOf ds ≤ fuel := by have := sizeOf_snd_lt_of_mem hmem; simp at hle; omega
            exact (ih ds (.obj kvs) hsz).1 hv
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨(scalarB_iff base v).2 h1, ?_, ?_, ?_, ?_⟩
        · cases v with
          | num q => exact (multipleOfB_iff mult q).2 (h2 q rfl)
          | _ => rfl
        · cases he : enumAny with
          | none => rfl
          | some es =>
            rw [List.any_eq_true]
            obtain ⟨e, he', hq⟩ := h3 es he
            exact ⟨e, he', (jsonEqB_iff v e).2 hq⟩
        · cases v with
          | arr xs =>
            obtain ⟨h4a, h4b, h4c, h4d⟩ := h4 xs rfl
            simp only [Bool.and_eq_true]
            refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
            · rw [List.all_eq_true]
              intro ⟨⟨s, hs⟩, i⟩ hmem
              rw [List.mem_zipIdx_iff_getElem?] at hmem
              have hpi : pref[i]? = some s := by
                simp only [List.getElem?_attach, Option.pmap_eq_some_iff] at hmem
                obtain ⟨s', _, hpi, heq⟩ := hmem
                cases heq; exact hpi
              dsimp only
              cases hx : xs[i]? with
              | none => rfl
              | some x =>
                have hsz : sizeOf s ≤ fuel := by have := sizeOf_lt_of_mem hs; simp at hle; omega
                exact (ih s x hsz).2 (h4a i s hpi x hx)
            · cases hit : items with
              | none => rfl
              | some s =>
                rw [List.all_eq_true]
                intro x hx
                rw [List.mem_iff_getElem?] at hx
                obtain ⟨j, hj⟩ := hx
                rw [List.getElem?_drop] at hj
                have hsz : sizeOf s ≤ fuel := by subst hit; simp at hle; omega
                exact (ih s x hsz).2 (h4b s hit (pref.length + j) x (by omega) hj)
            · cases hu : uniq with
              | false => rfl
              | true => exact (allUniqueJsonB_iff xs).2 (h4c hu)
            · cases hc : cont with
              | none => rfl
              | some p =>
                obtain ⟨cs, lo, hi⟩ := p
                obtain ⟨n, hcs, hlen⟩ := h4d cs lo hi hc
                have hsz : sizeOf cs ≤ fuel := by subst hc; simp at hle; omega
                have hcnt : CountSat (fun x => validate cs x = true) xs n :=
                  (countSat_iff_congr fun x _ => ih cs x hsz).2 hcs
                have heq := (countP_eq_iff_countSat (validate cs) xs n).2 hcnt
                dsimp only
                rw [heq]; exact (lenB_iff (some lo) hi n).2 hlen
          | _ => rfl
        · cases v with
          | obj kvs =>
            obtain ⟨h5a, h5b, h5c, h5d, h5e, h5f, h5g⟩ := h5 kvs rfl
            simp only [Bool.and_eq_true]
            refine ⟨⟨⟨⟨⟨?_, ?_⟩, (lenB_iff minP maxP _).2 h5d⟩, ?_⟩, ?_⟩, ?_⟩
            · rw [List.all_eq_true]
              intro k hk
              rw [List.any_eq_true]
              obtain ⟨x, hx⟩ := h5a k hk
              exact ⟨(k, x), hx, beq_self_eq_true k⟩
            · rw [List.all_eq_true]
              intro ⟨k, x⟩ hkx
              dsimp only
              cases hs : props.lookup k with
              | some s =>
                have hsz : sizeOf s ≤ fuel := by
                  have := sizeOf_snd_lt_of_mem (mem_of_lookup_eq_some hs); simp at hle; omega
                exact (ih s x hsz).2 (h5b k x hkx s hs)
              | none =>
                cases hadd : add with
                | none => rfl
                | some s =>
                  have hsz : sizeOf s ≤ fuel := by subst hadd; simp at hle; omega
                  exact (ih s x hsz).2 (h5c k x hkx hs s hadd)
            · cases hp : pnames with
              | none => rfl
              | some ps =>
                rw [List.all_eq_true]
                intro ⟨k, x⟩ hkx
                have hsz : sizeOf ps ≤ fuel := by subst hp; simp at hle; omega
                exact (ih ps (.str k) hsz).2 (h5e ps hp k x hkx)
            · rw [List.all_eq_true]
              intro ⟨k, rs⟩ hmem
              dsimp only
              cases hany : kvs.any (fun p => p.1 == k) with
              | false => rfl
              | true =>
                simp only [ite_true, List.all_eq_true, List.any_eq_true, beq_iff_eq]
                rw [List.any_eq_true] at hany
                obtain ⟨⟨k', x⟩, hx, heq⟩ := hany
                have hk' : k' = k := beq_iff_eq.1 heq
                cases hk'
                intro r hr
                obtain ⟨y, hy⟩ := h5f k rs hmem ⟨x, hx⟩ r hr
                exact ⟨(r, y), hy, rfl⟩
            · rw [List.all_eq_true]
              intro ⟨⟨k, ds⟩, hmem⟩ _
              dsimp only
              cases hany : kvs.any (fun p => p.1 == k) with
              | false => rfl
              | true =>
                simp only [ite_true]
                rw [List.any_eq_true] at hany
                obtain ⟨⟨k', x⟩, hx, heq⟩ := hany
                have hk' : k' = k := beq_iff_eq.1 heq
                cases hk'
                have hsz : sizeOf ds ≤ fuel := by have := sizeOf_snd_lt_of_mem hmem; simp at hle; omega
                exact (ih ds (.obj kvs) hsz).2 (h5g k ds hmem ⟨x, hx⟩)
          | _ => rfl
    case refine_2 =>
      intro v k
      cases s with
      | atom _ _ _ _ _ _ _ props _ add _ _ _ _ depSch =>
        cases v with
        | obj kvs =>
          rw [evalPropB.eq_def, EvalProp]
          simp only [Bool.or_eq_true, List.any_eq_true, List.mem_attach, true_and, Bool.and_eq_true,
            Subtype.exists, Prod.exists, beq_iff_eq]
          constructor
          · rintro ((h1 | h2) | ⟨dk, ds, hmem, ⟨⟨k', y, hky, hk'⟩, hva⟩, hep⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · subst hk'
              have hsz : sizeOf ds ≤ fuel := by
                have := sizeOf_snd_lt_of_mem hmem; simp at hle; omega
              exact Or.inr (Or.inr ⟨kvs, rfl, k', ds, hmem, ⟨y, hky⟩,
                (ih ds (.obj kvs) hsz).1 hva, (ihP ds (.obj kvs) k hsz).1 hep⟩)
          · rintro (h1 | h2 | ⟨kvs', hkv, dk, ds, hmem, ⟨y, hky⟩, hva, hep⟩)
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2)
            · cases hkv
              have hsz : sizeOf ds ≤ fuel := by
                have := sizeOf_snd_lt_of_mem hmem; simp at hle; omega
              exact Or.inr ⟨dk, ds, hmem, ⟨⟨dk, y, hky, rfl⟩,
                (ih ds (.obj kvs) hsz).2 hva⟩, (ihP ds (.obj kvs) k hsz).2 hep⟩
        | null | bool _ | num _ | str _ | arr _ =>
          rw [evalPropB.eq_def, EvalProp]
          simp
      | allOf xs | anyOf xs | oneOf xs =>
        rw [evalPropB.eq_def, EvalProp]
        simp only [List.any_eq_true, List.mem_attach, true_and, Bool.and_eq_true, Subtype.exists]
        constructor
        · rintro ⟨x, hx, hva, hep⟩
          have hsz : sizeOf x ≤ fuel := by have := sizeOf_lt_of_mem hx; simp at hle; omega
          exact ⟨x, hx, (ih x v hsz).1 hva, (ihP x v k hsz).1 hep⟩
        · rintro ⟨x, hx, hva, hep⟩
          have hsz : sizeOf x ≤ fuel := by have := sizeOf_lt_of_mem hx; simp at hle; omega
          exact ⟨x, hx, (ih x v hsz).2 hva, (ihP x v k hsz).2 hep⟩
      | not _ => simp [evalPropB.eq_def, EvalProp]
      | cond ifS thenS elseS =>
        have hif : sizeOf ifS ≤ fuel := by simp at hle; omega
        rw [evalPropB.eq_def, EvalProp.eq_def]
        cases hv : validate ifS v with
        | true =>
          have hifA : Accepts ifS v := (ih ifS v hif).1 hv
          simp only [hv, ite_true, Bool.or_eq_true, hifA, true_and, not_true, false_and, or_false,
            ihP ifS v k hif]
          cases thenS with
          | none => simp
          | some t =>
            have ht : sizeOf t ≤ fuel := by simp at hle; omega
            simp [Bool.and_eq_true, ih t v ht, ihP t v k ht]
        | false =>
          have hifN : ¬ Accepts ifS v := fun h => by rw [(ih ifS v hif).2 h] at hv; cases hv
          simp only [hv, Bool.false_eq_true, ite_false, hifN, false_and, not_false_eq_true, true_and,
            false_or]
          cases elseS with
          | none => simp
          | some e =>
            have he : sizeOf e ≤ fuel := by simp at hle; omega
            simp [Bool.and_eq_true, ih e v he, ihP e v k he]
      | pattern _ => simp [evalPropB.eq_def, EvalProp]
      | patProps pats _ add =>
        rw [evalPropB.eq_def, EvalProp]
        simp only [Bool.or_eq_true, List.any_eq_true, Prod.exists]
        constructor
        · rintro (h1 | ⟨rx, sub, hmem, hm⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨rx, sub, hmem, (Regex.matchesB_iff rx k).1 hm⟩
        · rintro (h1 | ⟨rx, sub, hmem, hm⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨rx, sub, hmem, (Regex.matchesB_iff rx k).2 hm⟩
      | unevalProps _ _ => simp [evalPropB.eq_def, EvalProp]
      | unevalItems inner _ =>
        have hin : sizeOf inner ≤ fuel := by simp at hle; omega
        rw [evalPropB.eq_def, EvalProp]
        exact ihP inner v k hin
    case refine_3 =>
      intro v i
      cases s with
      | atom _ _ _ pref items _ cont _ _ _ _ _ _ _ _ =>
        rw [evalItemB.eq_def, EvalItem.eq_def]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        cases cont with
        | none => simp
        | some c =>
          rcases c with ⟨cs, lo, hi⟩
          have hcs : sizeOf cs ≤ fuel := by simp at hle; omega
          cases v with
          | arr xs =>
            cases hxi : xs[i]? with
            | none => simp [hxi]
            | some x =>
              simp only [hxi, ih cs x hcs]
              constructor
              · rintro ((h1 | h2) | h3)
                · exact Or.inl h1
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨xs, rfl, x, hxi, h3⟩)
              · rintro (h1 | h2 | ⟨xs', hxs, x', hxi', h3⟩)
                · exact Or.inl (Or.inl h1)
                · exact Or.inl (Or.inr h2)
                · cases hxs; rw [hxi] at hxi'; cases hxi'; exact Or.inr h3
          | null | bool _ | num _ | str _ | obj _ => simp
      | allOf xs | anyOf xs | oneOf xs =>
        rw [evalItemB.eq_def, EvalItem]
        simp only [List.any_eq_true, List.mem_attach, true_and, Bool.and_eq_true, Subtype.exists]
        constructor
        · rintro ⟨x, hx, hva, hei⟩
          have hsz : sizeOf x ≤ fuel := by have := sizeOf_lt_of_mem hx; simp at hle; omega
          exact ⟨x, hx, (ih x v hsz).1 hva, (ihI x v i hsz).1 hei⟩
        · rintro ⟨x, hx, hva, hei⟩
          have hsz : sizeOf x ≤ fuel := by have := sizeOf_lt_of_mem hx; simp at hle; omega
          exact ⟨x, hx, (ih x v hsz).2 hva, (ihI x v i hsz).2 hei⟩
      | not _ => simp [evalItemB.eq_def, EvalItem]
      | cond ifS thenS elseS =>
        have hif : sizeOf ifS ≤ fuel := by simp at hle; omega
        rw [evalItemB.eq_def, EvalItem.eq_def]
        cases hv : validate ifS v with
        | true =>
          have hifA : Accepts ifS v := (ih ifS v hif).1 hv
          simp only [hv, ite_true, Bool.or_eq_true, hifA, true_and, not_true, false_and, or_false,
            ihI ifS v i hif]
          cases thenS with
          | none => simp
          | some t =>
            have ht : sizeOf t ≤ fuel := by simp at hle; omega
            simp [Bool.and_eq_true, ih t v ht, ihI t v i ht]
        | false =>
          have hifN : ¬ Accepts ifS v := fun h => by rw [(ih ifS v hif).2 h] at hv; cases hv
          simp only [hv, Bool.false_eq_true, ite_false, hifN, false_and, not_false_eq_true, true_and,
            false_or]
          cases elseS with
          | none => simp
          | some e =>
            have he : sizeOf e ≤ fuel := by simp at hle; omega
            simp [Bool.and_eq_true, ih e v he, ihI e v i he]
      | pattern _ => simp [evalItemB.eq_def, EvalItem]
      | patProps _ _ _ => simp [evalItemB.eq_def, EvalItem]
      | unevalProps inner _ =>
        have hin : sizeOf inner ≤ fuel := by simp at hle; omega
        rw [evalItemB.eq_def, EvalItem]
        exact ihI inner v i hin
      | unevalItems _ _ => simp [evalItemB.eq_def, EvalItem]

theorem validate_iff (s : Schema) (v : JVal) : validate s v = true ↔ Accepts s v :=
  (validate_eval_iff_aux (sizeOf s) s (Nat.le_refl _)).1 v

theorem evalPropB_iff (s : Schema) (v : JVal) (k : String) :
    evalPropB s v k = true ↔ EvalProp s v k :=
  (validate_eval_iff_aux (sizeOf s) s (Nat.le_refl _)).2.1 v k

theorem evalItemB_iff (s : Schema) (v : JVal) (i : Nat) :
    evalItemB s v i = true ↔ EvalItem s v i :=
  (validate_eval_iff_aux (sizeOf s) s (Nat.le_refl _)).2.2 v i

end SchemaFits

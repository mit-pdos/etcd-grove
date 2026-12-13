/- Lean-first (no Rocq counterpart).

**go-chord's internal vocabulary** (the go-chord prover's; not part of the frozen interface): what
its internal specs (`Chord/Spec/github_com/armon/go_chord/*`, beyond the six cross-package ones) are
written in, besides `Api.lean`'s slot bodies.

* `errOk e`: the error `e` is `nil` or one that `fmt` may format under `%s` (its `Error()` has a
  spec and needs nothing): what `fmt.Errorf("... %s", err)` and `mergeErrors` need of the errors
  go-chord passes on (persistent).
* `vnPrefix ok ps`: a list of vnode pointers that is non-nils, each `ok`, then nils (an answer of
  `FindSuccessors` before `Lookup` trims it).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api
public import Perennial.Proof.fmt.Args
public import Perennial.Golang.Theory.Chan.Idioms.Bag

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- **The error `e` has a message** (persistent): `nil`, or a value with an `Error() string` method
(and no `Format`) whose spec is `fmt.stringMethodSpec`: what `putError` calls (`err.Error()`), and
the error case of `fmt.argOk` (`errOk_argOk`), so `%s` formats it. (Until 2026-12-12 it was
`fmt.argOk` itself, whose first case, `ArgWf`, gives no `Error` spec.) -/
def errOk : GoInterface → IProp GF
  | .nil => iprop(True)
  | .ok ii => iprop(fmt.stringMethodSpec ii go!"Error" ∗
      ⌜methodSet ii.ty !! go!"Format" = none ∧ methodSet ii.ty !! go!"Error" = some fmt.noArgStringSig⌝)

instance errOk_persistent (e : GoInterface) : Persistent (errOk (GF := GF) e) := by
  cases e <;> unfold errOk <;> infer_instance

theorem errOk_nil : ⊢ errOk (GF := GF) interface.nil := by
  unfold errOk; itrivial

/-- An error with a message is one `fmt` can format. -/
theorem errOk_argOk (e : GoInterface) : errOk (GF := GF) e ⊢ fmt.argOk e := by
  cases e with
  | nil => iintro -; unfold fmt.argOk; itrivial
  | ok ii =>
    unfold errOk
    simp only [fmt.argOk]
    iintro ⟨#H, %Hm⟩
    iright; ileft
    iframe H
    ipureintro; exact Hm

/-- `errors.New`'s value (the error case of `fmt.argOk`, `errors.NewOk`) has a message. -/
theorem errOk_of_newOk (ii : GoInterfaceOk) :
    fmt.stringMethodSpec (GF := GF) ii go!"Error" ∗
      ⌜methodSet ii.ty !! go!"Format" = none ∧ methodSet ii.ty !! go!"Error" = some fmt.noArgStringSig⌝ ⊢
    errOk (.ok ii) := by
  unfold errOk; iintro H; iexact H

/-- An error it can format is the argument of a format whose one directive is `%s`
(`fmt.Errorf("... %s", err)`). -/
theorem errOk_argsOk_s (F : GoString) (hF : fmt.fmtDirectives F = some [⟨W8 115, false⟩])
    (e : GoInterface) : errOk (GF := GF) e ⊢ fmt.argsOk fmt.errorfVerbs F [e] := by
  iintro #He
  iapply fmt.argsOk_intro hF
  unfold fmt.argsOkAt fmt.argsOkAt
  isplitl
  · cases e with
    | nil => unfold fmt.argOkAt; itrivial
    | ok ii =>
      unfold fmt.argOkAt
      iright; iright; ileft
      isplitr
      · ipureintro
        refine ⟨by decide, rfl, ?_⟩
        intro h; exact absurd h (by decide)
      · iapply errOk_argOk $$ He
  · itrivial

/-- `errOk_argsOk_s` at `fmt`'s method verbs (`log.Printf("... %s", err)`). -/
theorem errOk_argsOk_s_method (F : GoString) (hF : fmt.fmtDirectives F = some [⟨W8 115, false⟩])
    (e : GoInterface) : errOk (GF := GF) e ⊢ fmt.argsOk fmt.methodVerbs F [e] := by
  iintro #He
  iapply fmt.argsOk_intro hF
  unfold fmt.argsOkAt fmt.argsOkAt
  isplitl
  · cases e with
    | nil => unfold fmt.argOkAt; itrivial
    | ok ii =>
      unfold fmt.argOkAt
      iright; iright; ileft
      isplitr
      · ipureintro
        refine ⟨by decide, rfl, ?_⟩
        intro h; exact absurd h (by decide)
      · iapply errOk_argOk $$ He
  · itrivial

/-- Two errors it can format are the arguments of a format whose two directives are `%s`
(`mergeErrors`' `fmt.Errorf("%s\n%s", err1, err2)`). -/
theorem errOk_argsOk_ss (F : GoString)
    (hF : fmt.fmtDirectives F = some [⟨W8 115, false⟩, ⟨W8 115, false⟩])
    (e1 e2 : GoInterface) :
    errOk (GF := GF) e1 ∗ errOk (GF := GF) e2 ⊢ fmt.argsOk fmt.errorfVerbs F [e1, e2] := by
  iintro ⟨#He1, #He2⟩
  iapply fmt.argsOk_intro hF
  unfold fmt.argsOkAt fmt.argsOkAt fmt.argsOkAt
  have hs : ∀ e : GoInterface, errOk (GF := GF) e ⊢
      fmt.argOkAt fmt.errorfVerbs (⟨W8 115, false⟩ : fmt.Directive) e := by
    intro e
    iintro #He
    cases e with
    | nil => unfold fmt.argOkAt; itrivial
    | ok ii =>
      unfold fmt.argOkAt
      iright; iright; ileft
      isplitr
      · ipureintro
        refine ⟨by decide, rfl, ?_⟩
        intro h; exact absurd h (by decide)
      · iapply errOk_argOk $$ He
  isplitl
  · iapply hs $$ He1
  isplitl
  · iapply hs $$ He2
  · itrivial

/-- **Vnode pointers, non-nils (each `ok`) then nils** (persistent). -/
def vnPrefix (ok : VnodeV → Prop) (ps : List Loc) : IProp GF :=
  iprop(∃ a b : List Loc, ⌜ps = a ++ b ∧ (∀ p ∈ a, p ≠ null) ∧ ∀ p ∈ b, p = null⌝ ∗
    [∗list] p ∈ a, vnodePtr ok p)

instance vnPrefix_persistent (ok : VnodeV → Prop) (ps : List Loc) :
    Persistent (vnPrefix (GF := GF) ok ps) := by
  unfold vnPrefix; infer_instance

/-- **`p` is the decoded vnode `o`** (persistent): nil for `none`; for `some v` a non-nil `*Vnode`,
read-only, whose id's bytes (read-only) and host are `v`'s. What `putVnode` encodes and
`decoder.getVnode` builds. -/
def vnodeIs (o : Option VnodeV) (p : Loc) : IProp GF :=
  match o with
  | none => iprop(⌜p = null⌝)
  | some v => iprop(∃ vv : github_com.armon.go_chord.Vnode,
      ⌜p ≠ null ∧ vv.Host' = v.host⌝ ∗ p ↦□ vv ∗ vv.Id' ↦*□ v.id)

instance vnodeIs_persistent (o : Option VnodeV) (p : Loc) :
    Persistent (vnodeIs (GF := GF) o p) := by
  cases o <;> unfold vnodeIs <;> infer_instance

/-- **The decoder `d` is reading `bs`** (every read so far succeeded): its `b` a read-only slice of
`bs`, its `ok` true. -/
def decAt (d : Loc) (bs : List w8) : IProp GF :=
  iprop(∃ sl : GoSlice, d.[decoder, go!"b"] ↦ sl ∗ sl ↦*□ bs ∗ d.[decoder, go!"ok"] ↦ true)

/-- **`err` is the decoded error `e`**: `nil` for `none`; for `some m` a non-nil error `fmt` can
format. -/
def errIs (e : Option GoString) (err : GoInterface) : IProp GF :=
  match e with
  | none => iprop(⌜err = interface.nil⌝)
  | some _ => iprop(⌜err ≠ interface.nil⌝ ∗ errOk err)

instance errIs_persistent (e : Option GoString) (err : GoInterface) :
    Persistent (errIs (GF := GF) e err) := by
  cases e <;> unfold errIs <;> infer_instance

end defs

/-! ### The shape of a `vnPrefix` list, trimmed from its end -/

/-- Dropping a nil last element of non-nils-then-nils leaves non-nils-then-nils, with the same
non-nils. -/
theorem nilsuffix_dropLast {qs a b : List Loc} {q : Loc} (h : qs = a ++ b)
    (ha : ∀ p ∈ a, p ≠ null) (hb : ∀ p ∈ b, p = null) (hq : qs[qs.length - 1]? = some q)
    (hqn : q = null) : ∃ b', qs.dropLast = a ++ b' ∧ ∀ p ∈ b', p = null := by
  by_cases hbe : b = []
  · subst hbe
    simp only [List.append_nil] at h
    subst h
    have hmem : q ∈ qs := List.mem_of_getElem? hq
    exact absurd hqn (ha q hmem)
  · refine ⟨b.dropLast, ?_, ?_⟩
    · rw [h, List.dropLast_append_of_ne_nil hbe]
    · intro p hp
      exact hb p (List.dropLast_subset b hp)

/-- A non-nil last element of non-nils-then-nils: there are no nils. -/
theorem nilsuffix_last_nonnull {qs a b : List Loc} {q : Loc} (h : qs = a ++ b)
    (hb : ∀ p ∈ b, p = null) (hq : qs[qs.length - 1]? = some q) (hqn : q ≠ null) : b = [] := by
  by_cases hbe : b = []
  · exact hbe
  exfalso
  apply hqn
  apply hb
  subst h
  have hlen : (a ++ b).length - 1 = a.length + (b.length - 1) := by
    have : b.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hbe
    simp only [List.length_append]; omega
  rw [hlen, List.getElem?_append_right (by omega)] at hq
  simp only [Nat.add_sub_cancel_left] at hq
  exact List.mem_of_getElem? hq

/-! ### A vnode's successors as `Join` fills them in

`Join` copies the answer `news` of `FindSuccessors` into a vnode's successors, all nil before (it
has not started), one index at a time: after `j` of them, `succFill news j`. -/

/-- The successors after `j` of `news` are copied in. -/
def succFill (news : List Loc) (j : Nat) : List Loc :=
  news.take (Min.min j 8) ++ List.replicate (8 - Min.min j 8) null

theorem succFill_length {news : List Loc} {j : Nat} (h : j ≤ news.length) :
    (succFill news j).length = 8 := by
  simp only [succFill, List.length_append, List.length_take, List.length_replicate]; omega

theorem succFill_zero (news : List Loc) : succFill news 0 = List.replicate 8 null := by
  simp [succFill]

theorem succFill_set {news : List Loc} {j : Nat} {x : Loc} (hj : j < news.length) (h8 : j < 8)
    (hx : news[j]? = some x) : (succFill news j).set j x = succFill news (j + 1) := by
  have h1 : Min.min j 8 = j := by omega
  have h2 : Min.min (j + 1) 8 = j + 1 := by omega
  have hl : (news.take j).length = j := by simp only [List.length_take]; omega
  have hr : 8 - j = (8 - (j + 1)) + 1 := by omega
  simp only [succFill, h1, h2]
  rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self, hr, List.replicate_succ,
    List.set_cons_zero, List.take_add_one, hx]
  simp

theorem succFill_ge {news : List Loc} {j : Nat} (h8 : 8 ≤ j) :
    succFill news (j + 1) = succFill news j := by
  have h1 : Min.min (j + 1) 8 = 8 := by omega
  have h2 : Min.min j 8 = 8 := by omega
  simp only [succFill, h1, h2]

theorem succFill_mem {news : List Loc} {j : Nat} {x : Loc} (h : x ∈ succFill news j) :
    x = null ∨ x ∈ news := by
  simp only [succFill, List.mem_append] at h
  rcases h with h | h
  · exact Or.inr (List.mem_of_mem_take h)
  · exact Or.inl (List.eq_of_mem_replicate h)

theorem succFill_shape {news : List Loc} {j : Nat} (hne : ∀ p ∈ news, p ≠ null) :
    succShape (succFill news j) := by
  right
  refine ⟨news.take (Min.min j 8), List.replicate (8 - Min.min j 8) null, rfl, ?_, ?_⟩
  · intro p hp; exact hne p (List.mem_of_mem_take hp)
  · intro p hp; exact List.eq_of_mem_replicate hp

theorem eq_replicate_null {l : List Loc} (hl : l.length = 8) (hn : ∀ p ∈ l, p = null) :
    l = List.replicate 8 null := by
  rw [List.eq_replicate_iff]; exact ⟨hl, hn⟩

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- `ok` vnode pointers are not nil. -/
theorem vnodePtrs_nonnull (ok : VnodeV → Prop) (ps : List Loc) :
    ([∗list] p ∈ ps, vnodePtr (GF := GF) ok p) ⊢ ⌜∀ p ∈ ps, p ≠ null⌝ := by
  induction ps with
  | nil => iintro _; ipureintro; simp
  | cons p ps ih =>
    iintro ⟨Hp, Hps⟩
    ihave %H1 := ih $$ Hps
    unfold vnodePtr
    icases Hp with ⟨%v, %id, %Hn, -⟩
    ipureintro
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Hn
    · exact H1 q hq

/-- The filled-in successors are nil or `ok`. -/
theorem succFill_opt (ok : VnodeV → Prop) (news : List Loc) (j : Nat) :
    □ ([∗list] p ∈ news, vnodePtr (GF := GF) ok p) ⊢
      [∗list] p ∈ succFill news j, optVnodePtr ok p := by
  apply BigSepL.bigSepL_intro
  intro k x hx
  have hmem := List.mem_of_getElem? hx
  rcases succFill_mem hmem with h | h
  · iintro _; unfold optVnodePtr; ileft; ipureintro; exact h
  · iintro #H
    unfold optVnodePtr; iright
    iapply (BigSepL.bigSepL_mem h) $$ H

/-- `Unit`'s Go values are injective (there is one). (Perennial has no such instance: a general fact,
to propose there.) -/
instance intoValInj_unit : go.IntoValInj Unit := ⟨fun a b _ => by cases a; cases b; rfl⟩

/-- A decoded non-nil `ok` vnode is an `ok` vnode pointer. -/
theorem vnodeIs_ptr (ok : VnodeV → Prop) (o : Option VnodeV) (p : Loc) (h : someOk ok o) :
    vnodeIs (GF := GF) o p ⊢ vnodePtr ok p := by
  cases o with
  | none => exact absurd h (by simp [someOk])
  | some v =>
    unfold vnodeIs vnodePtr
    iintro ⟨%vv, %hv, #Hp, #Hid⟩
    obtain ⟨hn, hh⟩ := hv
    iexists vv, v.id
    iframe Hp Hid
    ipureintro
    refine ⟨hn, ?_⟩
    rw [hh]; exact h

theorem vnodeIs_ptrs (ok : VnodeV → Prop) (ps : List Loc) (vs : List (Option VnodeV))
    (h : ∀ o ∈ vs, someOk ok o) :
    ([∗list] p; o ∈ ps; vs, vnodeIs (GF := GF) o p) ⊢ [∗list] p ∈ ps, vnodePtr ok p := by
  induction ps generalizing vs with
  | nil => iintro -; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons p ps ih =>
    cases vs with
    | nil =>
      iintro H
      ihave %Hl := BigSepL2.bigSepL2_length $$ H
      simp at Hl
    | cons o vs =>
      iintro H
      icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨Hp, Hr⟩
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hp]
      · iapply vnodeIs_ptr ok o p (h o (by simp)) $$ Hp
      · iapply ih vs (fun x hx => h x (by simp [hx])) $$ Hr

/-- The TCP transport's lock resource is fractional (its maps' shares agree). -/
instance tcpLockP_fractional (ok : VnodeV → Prop) (lm im : Loc) :
    Fractional (tcpLockP (GF := GF) ok lm im) where
  fractional p q := by
    constructor
    · iintro H
      unfold tcpLockP
      icases H with ⟨%mv, %iv, Hl, Hi, #He⟩
      icases ((ownMap_fractional lm mv).fractional p q).1 $$ Hl with ⟨Hl1, Hl2⟩
      icases ((ownMap_fractional im iv).fractional p q).1 $$ Hi with ⟨Hi1, Hi2⟩
      isplitl [Hl1 Hi1]
      · iexists mv, iv; iframe Hl1 Hi1; iexact He
      · iexists mv, iv; iframe Hl2 Hi2; iexact He
    · iintro ⟨H1, H2⟩
      unfold tcpLockP
      icases H1 with ⟨%mv1, %iv1, Hl1, Hi1, #He⟩
      icases H2 with ⟨%mv2, %iv2, Hl2, Hi2, -⟩
      ihave %Hm := ownMap_agree lm _ _ mv1 mv2 $$ [Hl1 Hl2]
      · iframe
      ihave %Hiv := ownMap_agree im _ _ iv1 iv2 $$ [Hi1 Hi2]
      · iframe
      subst Hm Hiv
      iexists mv1, iv1
      iframe He
      isplitl [Hl1 Hl2]
      · iapply ((ownMap_fractional lm mv1).fractional p q).2; iframe
      · iapply ((ownMap_fractional im iv1).fractional p q).2; iframe

end laws

section bag
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- `shutChOk` is a bag of no content. -/
theorem shutChOk_bag (sd : Loc) :
    shutChOk (GF := GF) sd ⊣⊢ ∃ γ, isChanBag γ sd (fun _ : Bool => iprop(True : IProp GF)) := by
  rw [isChanBag_unseal]
  unfold shutChOk isChanBagDef chanBagInv
  apply BIBase.BiEntails.of_eq
  congr 1; funext γ; congr 2; congr 1; funext s
  congr 1
  rcases s with (_ | ⟨_, _⟩) | _ | _ | _ | _ | _ | _ <;> rfl

end bag

/-! ### The dialer's pairing of a reply with its request -/

section pairing
variable [GooseExts]

/-- Every encoded vnode takes at least 8 bytes (`getVnodes`' bound). -/
theorem encVnodes_flat_length_ge8 (vs : List (Option VnodeV)) :
    8 * vs.length ≤ (vs.map encVnode).flatten.length := by
  induction vs with
  | nil => simp
  | cons o vs ih =>
    have := encVnode_length_ge o
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    omega

theorem forall₂_getElem' {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
      ∀ i (h1 : i < l1.length) (h2 : i < l2.length), R l1[i] l2[i]
  | _, _, .cons h _, 0, _, _ => h
  | _, _, .cons _ t, i + 1, h1, h2 =>
    forall₂_getElem' t i (by simpa using h1) (by simpa using h2)

/-- **The pure core of the pairing**: the dialer wrote the requests `qs ++ [q]` and read the replies
`rs` (as many as `qs`) then one more frame `bd`; the acceptor's bytes are the replies `rs'` to the
requests `qs'`, which the dialer wrote (`qs'`'s frames and the dialer's comparable). Then `bd` is a
reply to `q`. -/
theorem pairing_pure (ok : VnodeV → Prop) {qs qs' : List Req} {q : Req} {rs rs' : List Rep}
    {bd : List w8} (hlen : qs.length = rs.length)
    (hqb : ∀ x ∈ qs ++ [q], (encReq x).length ≤ frameMax)
    (hrb : ∀ r ∈ rs, (encRep r).length ≤ frameMax) (hbd : bd.length ≤ frameMax)
    (hq'b : ∀ x ∈ qs', (encReq x).length ≤ frameMax)
    (hr'b : ∀ r ∈ rs', (encRep r).length ≤ frameMax)
    (hcmp : frames (qs'.map encReq) <+: frames ((qs ++ [q]).map encReq) ∨
      frames ((qs ++ [q]).map encReq) <+: frames (qs'.map encReq))
    (hpre : frames (rs.map encRep) ++ frame bd <+: frames (rs'.map encRep))
    (hF : List.Forall₂ (repFor ok) (qs'.take rs'.length) rs') :
    ∃ r, bd = encRep r ∧ repFor ok q r ∧ (encRep r).length ≤ frameMax := by
  have hA : ∀ a ∈ rs.map encRep, a.length ≤ frameMax := by
    intro a ha; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha; exact hrb r hr
  have hB : ∀ a ∈ rs'.map encRep, a.length ≤ frameMax := by
    intro a ha; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha; exact hr'b r hr
  have h1 := frames_frame_prefix (body := bd) (x := []) hA hB
    (by have := frameMax_lt; omega) (by rw [List.append_nil]; exact hpre)
  have hl1 := h1.length_le
  simp only [List.length_append, List.length_map, List.length_singleton] at hl1
  have hFl := hF.length_eq
  rw [List.length_take] at hFl
  have hi : rs.length < rs'.length := by omega
  have hi' : rs.length < qs'.length := by
    have : Min.min rs'.length qs'.length = rs'.length := by omega
    omega
  -- `bd` is the reply `rs'[i]`
  have hbd_eq : bd = encRep rs'[rs.length] := by
    have := h1.getElem (i := rs.length) (by simp)
    simpa using this
  -- the request `qs'[i]` is `q`
  have hQA : ∀ a ∈ qs'.map encReq, a.length ≤ frameMax := by
    intro a ha; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha; exact hq'b r hr
  have hQB : ∀ a ∈ (qs ++ [q]).map encReq, a.length ≤ frameMax := by
    intro a ha; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha; exact hqb r hr
  have hqeq : encReq qs'[rs.length] = encReq q := by
    rcases hcmp with h | h
    · have h2 := frames_prefix_inv hQA hQB h
      have hl := h2.length_le
      simp only [List.length_map, List.length_append, List.length_singleton] at hl
      have := h2.getElem (i := rs.length) (by simp; omega)
      simp only [List.getElem_map] at this
      rw [this, List.getElem_append_right (by omega)]
      simp [hlen]
    · have h2 := frames_prefix_inv hQB hQA h
      have := h2.getElem (i := rs.length) (by simp; omega)
      simp only [List.getElem_map] at this
      rw [← this, List.getElem_append_right (by omega)]
      simp [hlen]
  have hqi : qs'[rs.length] = q :=
    encReq_inj hqeq (by have := hq'b _ (List.getElem_mem hi'); have := frameMax_lt; omega)
  have hrf := forall₂_getElem' hF rs.length (by simp; omega) hi
  simp only [List.getElem_take] at hrf
  rw [hqi] at hrf
  exact ⟨rs'[rs.length], hbd_eq, hrf, hr'b _ (List.getElem_mem hi)⟩

variable [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [π : NetProtoGS]

/-- **The pairing**: the dialer of `cn`, which wrote the requests `qs ++ [q]` and read the replies
`rs` (one per request of `qs`) and then a frame `bd`, read a reply to `q`. -/
theorem reply_pairs (ok : VnodeV → Prop) (cn : Nat) (qs : List Req) (q : Req) (rs : List Rep)
    (bd : List w8) (hlen : qs.length = rs.length)
    (hqb : ∀ x ∈ qs ++ [q], (encReq x).length ≤ frameMax)
    (hrb : ∀ r ∈ rs, (encRep r).length ≤ frameMax) (hbd : bd.length ≤ frameMax) :
    sendTok (Gg := hG.goose_globalGS) cn false (reqProto ok) (frames ((qs ++ [q]).map encReq)) ∗
      recvTok (Gg := hG.goose_globalGS) cn false (repProto (Gg := hG.goose_globalGS) ok)
        (frames (rs.map encRep) ++ frame bd) ⊢
    sendTok (Gg := hG.goose_globalGS) cn false (reqProto ok) (frames ((qs ++ [q]).map encReq)) ∗
      recvTok (Gg := hG.goose_globalGS) cn false (repProto (Gg := hG.goose_globalGS) ok)
        (frames (rs.map encRep) ++ frame bd) ∗
      ⌜∃ r, bd = encRep r ∧ repFor ok q r ∧ (encRep r).length ≤ frameMax⌝ := by
  iintro ⟨Hs, Hr⟩
  icases recvTok_proto _ _ _ _ $$ Hr with ⟨Hr, Hp⟩
  icases sendTok_sentLb _ _ _ _ $$ Hs with ⟨Hs, #HlbW⟩
  iframe Hs Hr
  unfold protoPrefix
  icases Hp with (%h | ⟨%ext, %hpre, #Hext⟩)
  · exfalso
    have := congrArg List.length h
    simp [frame_length] at this
  unfold repProto
  icases Hext with ⟨%qs', %rs', #Hlb, %hx⟩
  obtain ⟨hext, hF, hq'b, hr'b⟩ := hx
  ihave %hcmp := sentLb_agree (Gg := hG.goose_globalGS) cn false (frames (qs'.map encReq))
    (frames ((qs ++ [q]).map encReq)) $$ [Hlb HlbW]
  · isplitl [Hlb]
    · iexact Hlb
    · iexact HlbW
  ipureintro
  subst hext
  exact pairing_pure ok hlen hqb hrb hbd hq'b hr'b hcmp hpre hF

end pairing

end github_com.armon.go_chord

end Perennial

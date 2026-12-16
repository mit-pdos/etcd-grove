/-
**`sync.Map`'s vocabulary and its memory**, over Perennial's Go model of `sync.Map`
(`goose/model/overlay/sync/map.go`, etcd-grove#94 pinP2, coordinator-E 7757960341 item 1): a `Map` is
`_ noCopy; _ [0]func(); head atomic.Pointer[mapEntry]`, the head of an immutable list of entries, newest
first, each a key with its value or a deletion (a tombstone), published once by the compare-and-swap of
`head` that pushes it. This module:

* restates `sync.Map`'s and `mapEntry`'s generated `TypedPointsto` instances (and the field accesses), the
  generated definitions word for word, without `sync`'s package `Assumptions`, of high priority, so that
  `syncMapOwn` and `syncMap_own_zero` are stated, as before, without that binder;
* defines the map's ownership, `syncMapOwn m M` (the map at `m` holds the string keys' values `M`):
  `head`'s full `ownPointer` and the persistent points-tos of the list from it, which denotes `M`;
* proves its two laws (`syncMapOwn_timeless`, `syncMap_own_zero`), and the specs of the model's helpers
  `mapCheckKey` and `mapLookup` at a string key (`wp_mapCheckKey`, `wp_mapLookup`), which the proofs of
  `Load`, `Store` and `Delete` (`Proof/sync/Map__{Load,Store,Delete}.lean`) use, with the two atomic
  steps on `head` under a writer's atomic update (`syncMap_load_abort`, `syncMap_cas`).

Until 2026-12-16 `syncMapOwn` was an `opaque` with its laws as axioms, and `sync.Map`'s memory two more
axioms over the axiomatized `internal/sync.HashTrieMap` (`notes/axiom-review/pinP2-syncmap.md`).
-/
module

public import Perennial.GeneratedProof.sync
public import Perennial.Proof.sync.Base
public import Perennial.Proof.sync.atomic.Base

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace syncMap

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

attribute [local instance] go.tagged_internal_inst

/-- `mapEntry`'s typed points-to: Perennial's generated `sync.mapEntry.mapEntry_typed_pointsto`, word for
word, without `sync`'s `Assumptions`. -/
instance (priority := high) mapEntry_typed_pointsto :
    TypedPointsto (GF := GF) _root_.Perennial.sync.mapEntry where
  typedPointstoDef l v dq := iprop(
    "key" ∷ typedPointsto (structFieldRef _root_.Perennial.sync.mapEntry go!"key" l) v.key' dq ∗
    "value" ∷ typedPointsto (structFieldRef _root_.Perennial.sync.mapEntry go!"value" l) v.value' dq ∗
    "deleted" ∷ typedPointsto (structFieldRef _root_.Perennial.sync.mapEntry go!"deleted" l) v.deleted' dq ∗
    "next" ∷ typedPointsto (structFieldRef _root_.Perennial.sync.mapEntry go!"next" l) v.next' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- `sync.Map`'s typed points-to: Perennial's generated `sync.Map.Map_typed_pointsto`, word for word,
without `sync`'s `Assumptions` (its field `head` at `mapEntry_typed_pointsto`). -/
instance (priority := high) syncMap_typed_pointsto :
    TypedPointsto (GF := GF) _root_.Perennial.sync.Map where
  typedPointstoDef l v dq := iprop(
    "«_#0»" ∷ typedPointsto (structFieldRef _root_.Perennial.sync.Map go!"_#0" l) v.«_#0'» dq ∗
    "«_#1»" ∷ typedPointsto (structFieldRef _root_.Perennial.sync.Map go!"_#1" l) v.«_#1'» dq ∗
    "head" ∷ typedPointsto (structFieldRef _root_.Perennial.sync.Map go!"head" l) v.head' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

variable [package_sem' : _root_.Perennial.sync.Assumptions]

/-- `mapEntry`'s memory respects it: as Perennial's generated `sync.mapEntry.mapEntry_into_val_typed`. -/
instance (priority := high) mapEntry_into_val_typed :
    IntoValTypedUnderlying (GF := GF) _root_.Perennial.sync.mapEntry
      _root_.Perennial.sync.mapEntry.underlying := by
  solve_into_val_typed_struct

/-- `sync.Map`'s memory respects it: as Perennial's generated `sync.Map.Map_into_val_typed`. -/
instance (priority := high) syncMap_into_val_typed :
    IntoValTypedUnderlying (GF := GF) _root_.Perennial.sync.Map _root_.Perennial.sync.Map.underlying := by
  solve_into_val_typed_struct

instance (priority := high) mapEntry_access_load_key (l : Loc) (v : _root_.Perennial.sync.mapEntry) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef _root_.Perennial.sync.mapEntry go!"key" l) v.key' dq)
      (typedPointsto (structFieldRef _root_.Perennial.sync.mapEntry go!"key" l) v.key' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

instance (priority := high) mapEntry_access_load_value (l : Loc) (v : _root_.Perennial.sync.mapEntry) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef _root_.Perennial.sync.mapEntry go!"value" l) v.value' dq)
      (typedPointsto (structFieldRef _root_.Perennial.sync.mapEntry go!"value" l) v.value' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

instance (priority := high) mapEntry_access_load_deleted (l : Loc) (v : _root_.Perennial.sync.mapEntry) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef _root_.Perennial.sync.mapEntry go!"deleted" l) v.deleted' dq)
      (typedPointsto (structFieldRef _root_.Perennial.sync.mapEntry go!"deleted" l) v.deleted' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

instance (priority := high) mapEntry_access_load_next (l : Loc) (v : _root_.Perennial.sync.mapEntry) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef _root_.Perennial.sync.mapEntry go!"next" l) v.next' dq)
      (typedPointsto (structFieldRef _root_.Perennial.sync.mapEntry go!"next" l) v.next' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

instance (priority := high) syncMap_access_load_head (l : Loc) (v : _root_.Perennial.sync.Map) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef _root_.Perennial.sync.Map go!"head" l) v.head' dq)
      (typedPointsto (structFieldRef _root_.Perennial.sync.Map go!"head" l) v.head' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

end def_

end syncMap

/-! ## The map's contents -/

/-- A string key as the interface value `sync.Map` stores it (`any(k)`, `k` a `string`). -/
abbrev strKey [GooseExts] [GoGlobalContext] (k : GoString) : GoInterface :=
  interface.mkOk go.string #k

section ent
variable [GooseExts] [GoGlobalContext]

/-- An entry of the model's list, abstractly: its key (a string, stored as `strKey key`), its value and
whether it is a deletion. -/
structure MapEnt where
  key : GoString
  value : GoInterface
  deleted : Bool

/-- The contents a list of entries denotes, newest first: each entry sets or deletes its key over the
older ones. -/
def mapDenote : List MapEnt → GMap GoString GoInterface
  | [] => ∅
  | e :: es => if e.deleted then (mapDenote es).delete e.key else (mapDenote es).insert e.key e.value

theorem mapDenote_lookup (e : MapEnt) (es : List MapEnt) (k : GoString) :
    mapDenote (e :: es) !! k =
      if e.key = k then (if e.deleted then none else some e.value) else mapDenote es !! k := by
  simp only [mapDenote]
  by_cases hk : e.key = k
  · subst hk
    cases e.deleted <;> simp
  · cases e.deleted <;> simp [hk]

/-- The model's entry value of `e`, its next pointer `nx`. -/
def mapEntVal (e : MapEnt) (nx : Loc) : sync.mapEntry :=
  { key' := strKey e.key, value' := e.value, deleted' := e.deleted, next' := nx }

end ent

section list
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The list of entries from `h` is `es`: each entry's persistent points-to (entries are never written
after they are published), `nil` at the end. -/
def mapList : Loc → List MapEnt → IProp GF
  | h, [] => iprop(⌜h = null⌝)
  | h, e :: es => iprop(∃ nx, typedPointsto h (mapEntVal e nx) DFrac.discard ∗ mapList nx es)

instance mapList_persistent (h : Loc) (es : List MapEnt) : Persistent (mapList (GF := GF) h es) := by
  induction es generalizing h with
  | nil => unfold mapList; infer_instance
  | cons e es ih => unfold mapList; infer_instance

theorem mapList_cons (h nx : Loc) (e : MapEnt) (es : List MapEnt) :
    typedPointsto h (mapEntVal e nx) DFrac.discard ∗ mapList (GF := GF) nx es ⊢ mapList h (e :: es) := by
  iintro ⟨He, Hl⟩
  rw [mapList.eq_2]
  iexists nx
  isplitl [He]
  · iexact He
  · iexact Hl

instance mapList_timeless (h : Loc) (es : List MapEnt) : Timeless (mapList (GF := GF) h es) := by
  induction es generalizing h with
  | nil => unfold mapList; infer_instance
  | cons e es ih => unfold mapList; infer_instance

end list

section own
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `head`'s location in the `sync.Map` at `m`. -/
abbrev syncMapHead [GoLocalContext] [GoSemanticsFunctions] (m : Loc) : Loc := structFieldRef _root_.Perennial.sync.Map go!"head" m

/-- **The `sync.Map` at `m` holds the string keys' values `M`** (exclusive): the whole of `head`, pointing
to a list of entries that denotes `M`. Its keys are those stored as `strKey k`; a map that is only ever
used with string keys is described entirely.

It is a resource of the heap of `hG`: the distributed and crash adequacy theorems bind its local part
afresh per machine and at each restart, so an ownership made in one process (a generation, a machine)
says nothing of the map at the same location in another (h65's review,
`notes/axiom-review/quepaxa-serve-wild-syncmap.md`). -/
def syncMapOwn (m : Loc) (M : GMap GoString GoInterface) : IProp GF :=
  iprop(∃ (h : Loc) (es : List MapEnt),
    sync.atomic.ownPointer (GF := GF) (hG := hG) (T' := _root_.Perennial.sync.mapEntry) (syncMapHead m) (DFrac.own 1) h ∗
    mapList h es ∗ ⌜mapDenote es = M⌝)

/-- The map's ownership is timeless. Lets a proof keep it in an invariant and open it without a later. -/
instance syncMapOwn_timeless (m : Loc) (M : GMap GoString GoInterface) :
    Timeless (syncMapOwn (hG := hG) m M) := by
  unfold syncMapOwn; infer_instance

/-- **A zero `sync.Map`** (Go's `var m sync.Map`, or the field of a zeroed struct) **is an empty map**:
its `head` is `nil`, the empty list. Go documents "The zero Map is empty and ready for use"
(`sync/map.go:25`). The whole points-to is consumed. -/
theorem syncMap_own_zero (m : Loc) :
    ⊢ typedPointsto (GF := GF) m (zero_val _root_.Perennial.sync.Map) (DFrac.own 1) ==∗
      syncMapOwn (hG := hG) m ∅ := by
  iintro Hm
  iStructNamed Hm
  imodintro
  unfold syncMapOwn
  iexists null, []
  rw [sync.atomic.ownPointer_unseal]
  unfold sync.atomic.ownPointerDef
  unfold mapList
  isplitl [head]
  · iexact head
  isplitl []
  · ipureintro; rfl
  ipureintro; rfl

end own

/-! ## The helpers' specs, at a string key -/

/-- The keys a string-keyed `sync.Map`'s model compares: strings, in interfaces. -/
@[reducible] def strKeys [GooseExts] [GoGlobalContext] : MapKeys GoInterface := ⟨fun i => ∃ s, i = strKey s⟩

section helpers
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

attribute [local instance high] strKeys

include sem in
theorem strKey_inj (s s' : GoString) : strKey s = strKey s' ↔ s = s' := by
  constructor
  · intro h
    rw [interface_mkOk_inj] at h
    exact go.intoVal_inj h.2
  · rintro rfl; rfl

/-- `any(s) == any(s')` is `s = s'`. -/
theorem wp_strKey_eq (s s' : GoString) (st : Stuckness) (E : CoPset) (Φ : val → IProp GF) :
    Φ #(decide (s = s')) ⊢
      WP (App (Val (GoInstruction (GoOp GoEquals go.any))) (Val (PairV #(strKey s) #(strKey s'))))
        @ st; E {{ Φ }} := by
  iintro HΦ
  wp_auto
  iapply HΦ

/-- A string key is a safe key of a map of string keys. -/
theorem strKey_safe (s : GoString) : SafeMapKey (GF := GF) go.any (strKey s) where
  key_ok := ⟨s, rfl⟩
  wp_go_eq_map_key k' hk' st E Φ := by
    obtain ⟨s', rfl⟩ := hk'
    have hd : decide (strKey s = strKey s') = decide (s = s') := decide_eq_decide.mpr (strKey_inj (sem := sem) s s')
    rw [hd]
    exact wp_strKey_eq s s' st E Φ

end helpers

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.sync.Assumptions]

attribute [local instance high] strKeys

/-- `mapCheckKey(any(s))` returns: a string is hashable (the model's probe assignment compares the key
with itself, `map.insert`'s `InternalMapCheckKey`). -/
theorem wp_mapCheckKey (s : GoString) :
    {{ (True : IProp GF) }}
      (App (Val (@! _root_.Perennial.sync.mapCheckKey)) (Val #(strKey s)))
    {{ RET #(); True }} := by
  haveI := strKey_safe (GF := GF) s
  wp_start
  wp_alloc key_ptr as Hk
  wp_apply (wp_map_make1 (K := GoInterface) (V := GoInterface) go.any go.any) as %mp Hmp
  wp_apply (wp_mapInsert go.any mp _ (strKey s) interface.nil) $$ [$Hmp] as Hmp
  iapply HΦ
  itrivial

/-- `mapLookup(h, any(k))` on the list `es` from `h`: `k`'s value in the contents `es` denotes, or
`nil, false`. -/
theorem wp_mapLookup (h : Loc) (es : List MapEnt) (k : GoString) :
    {{ mapList (GF := GF) h es }}
      (App (App (Val (@! _root_.Perennial.sync.mapLookup)) (Val #h)) (Val #(strKey k)))
    {{ RET (PairV #((mapDenote es !! k).getD interface.nil) #((mapDenote es !! k).isSome)); True }} := by
  wp_start as #Hl
  wp_auto
  ihave HI : (∃ (p : Loc) (es' : List MapEnt), "e" ∷ e_ptr ↦ p ∗ "#Hl" ∷ mapList (GF := GF) p es' ∗
      "%Hes" ∷ ⌜mapDenote es !! k = mapDenote es' !! k⌝ : IProp GF) $$ [e]
  · iexists h, es
    isplitl [e]
    · iexact e
    isplitr
    · iexact Hl
    ipureintro; rfl
  wp_for HI
  cases es' with
  | nil =>
    isimp only [mapList] at Hl
    icases Hl with %Hp
    subst Hp
    simp only [_root_.decide_true, Bool.not_true, intoVal_eq_iff, Bool.false_eq_true, decide_false,
      ↓reduceIte]
    wp_auto
    have h0 : mapDenote [] !! k = none := by simp [mapDenote]
    rw [Hes, h0]
    simp only [Option.getD_none, Option.isSome_none]
    iapply HΦ
    itrivial
  | cons en es'' =>
    isimp only [mapList] at Hl
    icases Hl with ⟨%nx, #He, #Hl'⟩
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ He
    simp only [Hnn, decide_false, Bool.not_false, _root_.decide_true, ↓reduceIte]
    wp_auto
    rw [mapDenote_lookup] at Hes
    wp_if_destruct
    · simp only [↓reduceIte] at Hes
      cases hd : en.deleted
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at Hes
        wp_auto
        wp_for_post
        rw [Hes]
        simp only [Option.getD_some, Option.isSome_some]
        iapply HΦ
        itrivial
      · simp only [hd, ↓reduceIte] at Hes
        wp_auto
        wp_for_post
        rw [Hes]
        simp only [Option.getD_none, Option.isSome_none]
        iapply HΦ
        itrivial
    · simp only [mapEntVal]
      wp_for_post
      iframe
      iexists nx, es''
      iframe
      isplitr
      · iexact Hl'
      ipureintro
      rw [Hes]
      simp [Ne.symm Hif]

end wps

/-! ## The atomic steps on `head`, under a writer's atomic update -/

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.sync.Assumptions]

/-- A load of `head` under the atomic update of a writer (`f` its change to the contents): the update
is not committed (aborted), and comes back. -/
theorem syncMap_load_abort (m : Loc) (f : GMap GoString GoInterface → GMap GoString GoInterface)
    (Φ : val → IProp GF) (Ψ : Loc → IProp GF) :
    ⊢ (AU <{ ∃∃ (M : GMap GoString GoInterface), syncMapOwn (hG := hG) m M }> @ ⊤, ∅
        <{ syncMapOwn (hG := hG) m (f M), COMM Φ #() }>) -∗
      (∀ h : Loc, (AU <{ ∃∃ (M : GMap GoString GoInterface), syncMapOwn (hG := hG) m M }> @ ⊤, ∅
        <{ syncMapOwn (hG := hG) m (f M), COMM Φ #() }>) -∗ Ψ h) -∗
      |={⊤,∅}=> ▷ ∃ v : Loc, sync.atomic.ownPointer (GF := GF) (hG := hG)
          (T' := _root_.Perennial.sync.mapEntry) (syncMapHead m) (DFrac.own 1) v ∗
        (sync.atomic.ownPointer (GF := GF) (hG := hG) (T' := _root_.Perennial.sync.mapEntry)
          (syncMapHead m) (DFrac.own 1) v ={∅,⊤}=∗ Ψ v) := by
  iintro HAU HΨ
  ihave Hacc := aupd_aacc $$ HAU
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil] at Hacc
  icases Hacc with ⟨%M, Hown, Hcl⟩
  irevert Hown
  dsimp only [Std.Tele.app]
  iintro Hown
  unfold syncMapOwn
  icases Hown with ⟨%h, %es, Hp, #Hl, %Hd⟩
  imodintro
  inext
  iexists h
  iframe Hp
  iintro Hp
  icases Hcl with ⟨Hab, -⟩
  imod Hab $$ [Hp] with HAU
  · iexists h, es
    iframe Hp Hl
    ipureintro; exact Hd
  imodintro
  iapply HΨ $$ HAU

/-- A compare-and-swap of `head` from `h` to a new entry `nl` over `h`, under the atomic update of a
writer whose change to the contents is the entry's (`hf`): if `head` is still `h`, the update commits;
otherwise it is aborted, and comes back. -/
theorem syncMap_cas (m h nl : Loc) (e : MapEnt)
    (f : GMap GoString GoInterface → GMap GoString GoInterface)
    (hf : ∀ es, mapDenote (e :: es) = f (mapDenote es)) (Φ : val → IProp GF) (Ψ : Loc → IProp GF) :
    ⊢ (AU <{ ∃∃ (M : GMap GoString GoInterface), syncMapOwn (hG := hG) m M }> @ ⊤, ∅
        <{ syncMapOwn (hG := hG) m (f M), COMM Φ #() }>) -∗
      typedPointsto nl (mapEntVal e h) DFrac.discard -∗
      (Φ #() -∗ Ψ h) -∗
      ((AU <{ ∃∃ (M : GMap GoString GoInterface), syncMapOwn (hG := hG) m M }> @ ⊤, ∅
        <{ syncMapOwn (hG := hG) m (f M), COMM Φ #() }>) -∗ ∀ v : Loc, ⌜v ≠ h⌝ -∗ Ψ v) -∗
      |={⊤,∅}=> ▷ ∃ (v : Loc) (dq : DFrac), sync.atomic.ownPointer (GF := GF) (hG := hG)
          (T' := _root_.Perennial.sync.mapEntry) (syncMapHead m) dq v ∗
        ⌜dq = if v = h then DFrac.own 1 else dq⌝ ∗
        (sync.atomic.ownPointer (GF := GF) (hG := hG) (T' := _root_.Perennial.sync.mapEntry)
          (syncMapHead m) dq (if v = h then nl else v) ={∅,⊤}=∗ Ψ v) := by
  iintro HAU #Hnl Hok Hfail
  ihave Hacc := aupd_aacc $$ HAU
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil] at Hacc
  icases Hacc with ⟨%M, Hown, Hcl⟩
  irevert Hown
  dsimp only [Std.Tele.app]
  iintro Hown
  unfold syncMapOwn
  icases Hown with ⟨%h', %es, Hp, #Hl, %Hd⟩
  imodintro
  inext
  iexists h', DFrac.own 1
  iframe Hp
  isplitr
  · ipureintro; split <;> rfl
  iintro Hp
  by_cases hh : h' = h
  · subst hh
    simp only [↓reduceIte]
    icases Hcl with ⟨-, Hco⟩
    isimp only [tforall_nil, Std.Tele.app, ULift.down] at Hco
    imod Hco $$ [Hp] with HΦ
    · iexists nl, e :: es
      iframe Hp
      isplitl []
      · iapply mapList_cons
        isplitl []
        · iexact Hnl
        · iexact Hl
      ipureintro
      rw [hf, Hd]
    imodintro
    iapply Hok $$ HΦ
  · simp only [hh, ↓reduceIte]
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ [Hp] with HAU
    · iexists h', es
      iframe Hp Hl
      ipureintro; exact Hd
    imodintro
    iapply Hfail $$ HAU %h' %hh

end steps

end EtcdGrove
end Perennial

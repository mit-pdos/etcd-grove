/-
Lean-first (no Rocq counterpart).

# txnwork: the client's models of the call path's values (kv scw, 2026-12-06)

What the call path (`callRange`, `callPut`, `callDel`, `callTxn` and their builders) hands the
client, as the client's models (`client/v3/InvOp.lean`, `InvCmp.lean`), each a function of the
Go mirror's values (`ModelLemmas.lean`):

- `resultOpL r`, `cmpOpL r`: a comparison's operator string (`resultOp`) and its model;
- `cmpM c`: the `clientv3.Cmp` `cmpOf(c)` builds;
- `rangeOptsM e o`, `delOptsM e`, `putOptsM ign`: the option transformers of the slices `rangeOpts`,
  `delOpts`, `putOpts` return;
- `kvOfE v`: the `KV` `kvsFrom` builds of a reply's key-value (`vrOf`'s `VR`);
- `failOutM f`, `errOutM`: the outputs `failOf` returns (a refusal's, an unknown outcome's), and the
  `outOwn` of a Go output without slices (`outOwn_mk_none`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Defs
public import Proof.go_etcd_io.etcd.client.v3.InvCmp
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas
public import Proof.go_etcd_io.etcd.cache.v3.EtcdModel
public import Proof.go_etcd_io.etcd.client.v3.ClientErr
public import Spec.go_etcd_io.etcd.client.v3.WithPrevKV

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section pure
variable [GooseExts]

/-- `resultOp(r)`: `RNotEqual`, `RGreater`, `RLess`, or `=` for anything else. -/
def resultOpL (r : w64) : GoString :=
  if r = W64 1 then go!"!=" else if r = W64 2 then go!">" else if r = W64 3 then go!"<" else go!"="

/-- The client's operator of `resultOp(r)`. -/
def cmpOpL (r : w64) : CmpOp :=
  if r = W64 1 then .neq else if r = W64 2 then .gt else if r = W64 3 then .lt else .eq

theorem cmpOpOf_resultOpL (r : w64) : cmpOpOf (resultOpL r) = some (cmpOpL r) := by
  unfold resultOpL cmpOpL
  repeat' split
  all_goals simp [cmpOpOf]

/-- **`cmpOf(c)`'s comparison before its range**: of the value (`CValue`), the version (`CVersion`), the
create revision (`CCreate`), the lease (`CLease`) or else the mod revision of `c`'s key, with `c`'s
operator and operand. -/
def cmpBaseM (c : Cmp) : CmpModel :=
  if c.Kind' = W64 0 then compareM (cmpKeyM .value c.Key') (cmpOpL c.Result') (.str c.Val')
  else if c.Kind' = W64 1 then compareM (cmpKeyM .version c.Key') (cmpOpL c.Result') (.num c.Num')
  else if c.Kind' = W64 3 then compareM (cmpKeyM .create c.Key') (cmpOpL c.Result') (.num c.Num')
  else if c.Kind' = W64 4 then compareM (cmpKeyM .lease c.Key') (cmpOpL c.Result') (.num c.Num')
  else compareM (cmpKeyM .mod c.Key') (cmpOpL c.Result') (.num c.Num')

/-- **`cmpOf(c)`'s comparison** (SCW 11: a lease comparison `CLease`, and a range `End`): `cmpBaseM c`,
over `[Key, End)` (`WithRange(End)`) when `End` is set. -/
def cmpM (c : Cmp) : CmpModel :=
  if c.End' = [] then cmpBaseM c else cmpWithRangeM c.End' (cmpBaseM c)

/-- The range end's option: none for the key alone, `WithFromKey()` for `FromKey`, else
`WithRange(end)`. -/
def endOptsM (e : GoString) : List (OpFull → OpFull) :=
  if e = fromKeyS then [withFromKeyM] else if e = [] then [] else [withRangeM e]

/-- **`rangeOpts(end, o)`'s options**: the range end's, `WithSort(Target, Order)`, `WithLimit` if
positive, `WithKeysOnly()` if set. -/
def rangeOptsM (e : GoString) (o : ROpt) : List (OpFull → OpFull) :=
  endOptsM e ++ [withSortM o.Target' o.Order'] ++
    (if 0 < sint.Z o.Limit' then [withLimitM o.Limit'] else []) ++
    (if o.KeysOnly' then [withKeysOnlyM] else [])

/-- **`delOpts(end)`'s options**: the range end's. -/
abbrev delOptsM (e : GoString) : List (OpFull → OpFull) := endOptsM e

/-- **`putOpts(ign)`'s options**: `WithIgnoreValue()` for `IgnValue`, `WithIgnoreLease()` for
`IgnLease`. -/
def putOptsM (ign : w64) : List (OpFull → OpFull) :=
  (if ign &&& W64 1 ≠ W64 0 then [withIgnoreValueM] else []) ++
    (if ign &&& W64 2 ≠ W64 0 then [withIgnoreLeaseM] else [])

/-- **`prevOpts(opts, prev)`'s options** (SCW 11): `opts`, with `WithPrevKV()` after them when `prev`. -/
def prevOptsM (gs : List (OpFull → OpFull)) (prev : Bool) : List (OpFull → OpFull) :=
  if prev then gs ++ [withPrevKVM] else gs

/-- **A reply's key-value as `kvsFrom` builds it** (`vrOf`'s `VR`). -/
def kvOfE (v : EtcdKv) : KV := ⟨v.key, ⟨v.value, v.modRev, v.version, v.createRev⟩⟩

/-- **A refusal's output** (`Output{Fail: f}`). -/
def failOutM (f : w64) : OutM := { zOut with fail := f }

/-- **An unknown outcome's output** (`Output{Err: true}`). -/
def errOutM : OutM := { zOut with err := true }

end pure

section typed
variable [GooseExts] [go_gctx : GoGlobalContext]

/-- **An error whose `EtcdError`s are `EtcdError` values** (Go's typing; what `err == rpctypes.X`,
`X` an `EtcdError`, needs to compare values: `clientErr`'s `AsTypeTyped`). -/
def etcdErrTyped (err : GoInterface) : Prop :=
  ∀ ii : GoInterfaceOk, err = GoInterface.ok ii → ii.ty = go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
    ∃ x : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError, (#x : val) = ii.v

end typed

section typedLemma
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- **A client's error is typed** (`clientErr`'s `AsTypeTyped`: `EtcdError` is not an interface
type, so an error of its dynamic type holds an `EtcdError` value). What `failOf`'s callers need
of the client's `kvErr`. -/
theorem etcdErrTyped_of_clientErr (err : GoInterface) (h : clientErr err) : etcdErrTyped err := by
  intro ii he hty
  have h2 := (h.2 ii he).2.1
  unfold errors.AsTypeTyped at h2
  have hu : underlying go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty =
      go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.underlying := go.is_underlying
  rw [hu] at h2
  simp only [go.isInterfaceType] at h2
  exact h2 hty

end typedLemma

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- An output whose scalar fields are `m`'s, with its results, key-values and previous key-values. -/
theorem outOwn_mkP (y : Output) (m : OutM) (rs : List TRes)
    (h : y.Err' = m.err ∧ y.Fail' = m.fail ∧ y.Rev' = m.rev ∧ y.N' = m.n ∧ y.Ok' = m.ok ∧
      y.Count' = m.count ∧ y.More' = m.more) :
    (y.Res' ↦*□ rs ∗ ([∗list] r;rm ∈ rs;m.res, tresOwn r rm) ∗ y.KVs' ↦*□ m.kvs ∗
      y.Prev' ↦*□ m.prev : IProp GF) ⊢ outOwn y m := by
  iintro ⟨#Hr, #Hrs, #Hk, #Hp⟩
  iunfold outOwn
  isplit
  · ipureintro; exact h
  isplit
  · iexists rs
    isplit
    · iexact Hr
    · iexact Hrs
  · isplit
    · iexact Hk
    · iexact Hp

/-- An output whose scalar fields are `m`'s, with its results and key-values (no previous
key-values: a nil slice). -/
theorem outOwn_mk (y : Output) (m : OutM) (rs : List TRes)
    (h : y.Err' = m.err ∧ y.Fail' = m.fail ∧ y.Rev' = m.rev ∧ y.N' = m.n ∧ y.Ok' = m.ok ∧
      y.Count' = m.count ∧ y.More' = m.more)
    (hp : y.Prev' = slice.nil := by rfl) (hpm : m.prev = [] := by rfl) :
    (y.Res' ↦*□ rs ∗ ([∗list] r;rm ∈ rs;m.res, tresOwn r rm) ∗ y.KVs' ↦*□ m.kvs : IProp GF) ⊢
      outOwn y m := by
  iintro ⟨#Hr, #Hrs, #Hk⟩
  iapply outOwn_mkP y m rs h
  rw [hp, hpm]
  isplit
  · iexact Hr
  isplit
  · iexact Hrs
  isplit
  · iexact Hk
  · iapply ownSlice_nil

/-- An output without results or key-values (its slices nil). -/
theorem outOwn_mk_none (y : Output) (m : OutM) (hr : y.Res' = slice.nil) (hm : m.res = [])
    (hk : y.KVs' = slice.nil) (hkm : m.kvs = [])
    (h : y.Err' = m.err ∧ y.Fail' = m.fail ∧ y.Rev' = m.rev ∧ y.N' = m.n ∧ y.Ok' = m.ok ∧
      y.Count' = m.count ∧ y.More' = m.more)
    (hp : y.Prev' = slice.nil := by rfl) (hpm : m.prev = [] := by rfl) :
    ⊢ (outOwn y m : IProp GF) := by
  iapply outOwn_mk y m [] h hp hpm
  isplit
  · rw [hr]; iapply ownSlice_nil
  isplit
  · rw [hm]; iapply BigSepL2.bigSepL2_nil.2; iempintro
  · rw [hk, hkm]; iapply ownSlice_nil

/-- An output with no key-values or results, and the previous key-values `m.prev` (SCW 11). -/
theorem outOwn_mk_prev (y : Output) (m : OutM) (hr : y.Res' = slice.nil) (hm : m.res = [])
    (hk : y.KVs' = slice.nil) (hkm : m.kvs = [])
    (h : y.Err' = m.err ∧ y.Fail' = m.fail ∧ y.Rev' = m.rev ∧ y.N' = m.n ∧ y.Ok' = m.ok ∧
      y.Count' = m.count ∧ y.More' = m.more) :
    (y.Prev' ↦*□ m.prev : IProp GF) ⊢ outOwn y m := by
  iintro #Hp
  iapply outOwn_mkP y m [] h
  isplit
  · rw [hr]; iapply ownSlice_nil
  isplit
  · rw [hm]; iapply BigSepL2.bigSepL2_nil.2; iempintro
  isplit
  · rw [hk, hkm]; iapply ownSlice_nil
  · iexact Hp

/-- **The unknown outcome's output, as a Go value** (`Output{Err: true}`: its slices nil). -/
def errOutput : Output := { (zero_val Output) with Err' := true }

/-- The unknown outcome's output holds `errOutM`. -/
theorem outOwn_errOutput : ⊢ (outOwn errOutput errOutM : IProp GF) :=
  outOwn_mk_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **An owned `[]OpOption` slice being built** (by `append`): its closures with the transformers
`gs`, its capacity owned. -/
def optsOwn (sl : GoSlice) (gs : List (OpFull → OpFull)) : IProp GF :=
  iprop(∃ fs : List GoFunc, sl ↦* fs ∗ ownSliceCap GoFunc sl (DFrac.own 1) ∗
    [∗list] f;g ∈ fs;gs, optSpec f g)

/-- An empty slice literal. -/
theorem optsOwn_nil (sl : GoSlice) :
    (sl ↦* ([] : List GoFunc) ∗ ownSliceCap GoFunc sl (DFrac.own 1) : IProp GF) ⊢ optsOwn sl [] := by
  iintro ⟨Hs, Hc⟩
  iunfold optsOwn
  iexists []
  iframe Hs Hc
  iapply BigSepL2.bigSepL2_nil.2; iempintro

/-- `append` of one closure (what `wp_slice_append` returns). -/
theorem optsOwn_snoc (sl : GoSlice) (fs : List GoFunc) (gs : List (OpFull → OpFull)) (f : GoFunc)
    (g : OpFull → OpFull) :
    (sl ↦* (fs ++ [f]) ∗ ownSliceCap GoFunc sl (DFrac.own 1) ∗ ([∗list] f;g ∈ fs;gs, optSpec f g) ∗
      optSpec f g : IProp GF) ⊢ optsOwn sl (gs ++ [g]) := by
  iintro ⟨Hs, Hc, Hl, #Hf⟩
  iunfold optsOwn
  iexists fs ++ [f]
  iframe Hs Hc
  iapply BigSepL2.bigSepL2_snoc.2
  iframe Hl
  iexact Hf

/-- A one-closure slice literal, owned. -/
theorem optsOwn_one (sl : GoSlice) (f : GoFunc) (g : OpFull → OpFull) :
    (sl ↦* [f] ∗ ownSliceCap GoFunc sl (DFrac.own 1) ∗ optSpec f g : IProp GF) ⊢ optsOwn sl [g] := by
  iintro ⟨Hs, Hc, #Hf⟩
  iunfold optsOwn
  iexists [f]
  iframe Hs Hc
  iapply BigSepL2.bigSepL2_cons.2
  iframe Hf
  iapply BigSepL2.bigSepL2_nil.2; iempintro

/-- **A built slice, read-only**: `optsAt`. -/
theorem optsAt_of_own (sl : GoSlice) (fs : List GoFunc) (gs : List (OpFull → OpFull)) :
    (sl ↦*□ fs ∗ [∗list] f;g ∈ fs;gs, optSpec f g : IProp GF) ⊢ optsAt sl gs := by
  iintro ⟨#Hs, Hl⟩
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hl
  ihave #Hl : □ ([∗list] f;g ∈ fs;gs, optSpec (GF := GF) f g) $$ [Hl]
  · iintuitionistic Hl
    iexact Hl
  iunfold optsAt
  iexists fs
  iframe Hs
  isplitr
  · ipureintro; exact Hlen
  imodintro
  iintro %i %f %g %Hf %Hg
  iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ f g => optSpec (GF := GF) f g) Hf Hg) $$ Hl

/-- **An owned slice, frozen** (the caller hands it to the client read-only). -/
theorem optsOwn_persist (sl : GoSlice) (gs : List (OpFull → OpFull)) :
    optsOwn (GF := GF) sl gs ⊢ |==> optsAt sl gs := by
  iintro Ho
  iunfold optsOwn at Ho
  icases Ho with ⟨%fs, Hs, -, Hl⟩
  ipersist Hs
  imodintro
  iapply optsAt_of_own $$ [$Hs $Hl]

/-- A one-closure slice literal, read-only. -/
theorem optsAt_one (sl : GoSlice) (f : GoFunc) (g : OpFull → OpFull) :
    (sl ↦*□ [f] ∗ optSpec f g : IProp GF) ⊢ optsAt sl [g] := by
  iintro ⟨#Hs, #Hf⟩
  iapply optsAt_of_own sl [f] [g]
  iframe Hs
  iapply BigSepL2.bigSepL2_cons.2
  iframe Hf
  iapply BigSepL2.bigSepL2_nil.2; iempintro

/-- An empty slice literal, read-only. -/
theorem optsAt_zero (sl : GoSlice) : (sl ↦*□ ([] : List GoFunc) : IProp GF) ⊢ optsAt sl [] := by
  iintro #Hs
  iapply optsAt_of_own sl [] []
  iframe Hs
  iapply BigSepL2.bigSepL2_nil.2; iempintro

instance optSpecRes_persistent' (f : GoFunc) (g : OpFull → OpFull) (R : IProp GF) :
    Persistent (optSpecRes f g R) := by
  unfold optSpecRes; infer_instance

/-- **An owned `[]OpOption` slice being built, its closures needing `R`** (`optSpecRes`). -/
def optsOwnR (sl : GoSlice) (gs : List (OpFull → OpFull)) (R : IProp GF) : IProp GF :=
  iprop(∃ fs : List GoFunc, sl ↦* fs ∗ ownSliceCap GoFunc sl (DFrac.own 1) ∗
    [∗list] f;g ∈ fs;gs, optSpecRes f g R)

/-- Closures needing nothing need any `R`. -/
theorem optsOwnR_of_own (sl : GoSlice) (gs : List (OpFull → OpFull)) (R : IProp GF) :
    optsOwn sl gs ⊢ optsOwnR sl gs R := by
  iintro Ho
  iunfold optsOwn at Ho
  icases Ho with ⟨%fs, Hs, Hc, Hl⟩
  iunfold optsOwnR
  iexists fs
  iframe Hs Hc
  iapply BigSepL2.bigSepL2_mono_of_forall (fun {_ f g} => optSpec_res f g R) $$ Hl

/-- `append` of one closure. -/
theorem optsOwnR_snoc (sl : GoSlice) (fs : List GoFunc) (gs : List (OpFull → OpFull)) (f : GoFunc)
    (g : OpFull → OpFull) (R : IProp GF) :
    (sl ↦* (fs ++ [f]) ∗ ownSliceCap GoFunc sl (DFrac.own 1) ∗
      ([∗list] f;g ∈ fs;gs, optSpecRes f g R) ∗ optSpecRes f g R : IProp GF) ⊢
      optsOwnR sl (gs ++ [g]) R := by
  iintro ⟨Hs, Hc, Hl, #Hf⟩
  iunfold optsOwnR
  iexists fs ++ [f]
  iframe Hs Hc
  iapply BigSepL2.bigSepL2_snoc.2
  iframe Hl
  iexact Hf

/-- **A built slice, read-only**: `optsAtRes`. -/
theorem optsAtRes_of_own (sl : GoSlice) (fs : List GoFunc) (gs : List (OpFull → OpFull)) (R : IProp GF) :
    (sl ↦*□ fs ∗ [∗list] f;g ∈ fs;gs, optSpecRes f g R : IProp GF) ⊢ optsAtRes sl gs R := by
  iintro ⟨#Hs, Hl⟩
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hl
  ihave #Hl : □ ([∗list] f;g ∈ fs;gs, optSpecRes (GF := GF) f g R) $$ [Hl]
  · iintuitionistic Hl
    iexact Hl
  iunfold optsAtRes
  iexists fs
  iframe Hs
  isplitr
  · ipureintro; exact Hlen
  imodintro
  iintro %i %f %g %Hf %Hg
  iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ f g => optSpecRes (GF := GF) f g R) Hf Hg) $$ Hl

end defs

end etcd_txnlin
end EtcdGrove
end Perennial

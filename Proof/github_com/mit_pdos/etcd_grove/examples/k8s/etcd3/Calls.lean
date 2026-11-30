/-
Lean-first (no Rocq counterpart).

# k8setcd3: what `call` and `errOut` are stated with (stage 6f)

- `errIs err y`: `errOut(err)` is `y`: a `*StorageError` "not found" or "key exists" (its key and
  resource version), or "invalid object" (its key and, stage 7g, its inner error's message), a callback's sentinel (`errDeleteRejected`, `errUpdateRejected`:
  `ERejected`), or any other error (`EOther`: not a `*StorageError` and neither sentinel).
- `unkErr_errIs`: an error of the store whose outcome is unknown (`unkErr`) is the last kind: an
  `InternalError`, the driver codec's (none), or the client's (`clientErr_other`): the client's
  error is no caller's `errors.New` value (D37's `errCellOk`: the sentinels' cells hold the
  driver's messages, `errVarOk`), holds a pointer if it is an `*errorString` (`errCellOk_ptr`),
  and is a leaf error (`clientErr`), which `*StorageError` is not (its `Unwrap`, the method-set
  premise `storageErrTyOk`; "From the etcd client proof", item 5 of `notes/k8s-etcd3-plan.md`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.InvSteps
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Cache
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.KWatchStream
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.HistRevsDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ExportL

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI Iris.ProofMode k8s
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item)
open go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- The `*StorageError` type. -/
abbrev seTy : go.GoType :=
  go.GoType.PointerType k8s_io.apiserver.pkg.storage.StorageError.ty

/-- **An error `errOut` cannot place** (`EOther`): not a `*StorageError`, and neither of the
callbacks' sentinels (`eD`, `eU`, the variables' values); a `*errorString` (the sentinels' type,
compared by pointer) holds a pointer. -/
def ErrOther (eD eU err : GoInterface) : Prop :=
  err ≠ eD ∧ err ≠ eU ∧ ∃ ii : GoInterfaceOk, err = .ok ii ∧ ii.ty ≠ seTy ∧
    (ii.ty = go.GoType.PointerType _root_.Perennial.errors.errorString.ty → ∃ l : Loc, ii.v = #l)

/-- A sentinel's value (`errors.New`'s `*errorString`). -/
abbrev sentV (l : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #l

/-- **The client's errors are no `APIStatus`** (decision (A), etcd-grove-81, 2026-11-10; a lemma since
k8s 7e-1, `clientErrPlain_holds`, no longer a premise of the driver's specs):
the dynamic type of an error of etcd's client (`clientErr`) is outside `APIStatus`'s type set, so
`storage.IsTooLargeResourceVersion` (`errors.As` to `APIStatus`) does not recognize it. -/
def clientErrPlain : Prop :=
  ∀ ii : GoInterfaceOk, clientErr (GoInterface.ok ii) →
    go.typeSetContains ii.ty k8s_io.apimachinery.pkg.api.errors.APIStatus.ty = false

/-- **`clientErrPlain` holds** (k8s 7e-1: `clientErr` fixes the dynamic type, `clientErrTys`): none
of the four types' method sets (`*status.Error`: `Error`, `GRPCStatus`, `Is`; `EtcdError`: `Code`,
`Error`; `*errorString`: `Error`; `deadlineExceededError`: `Error`, `Temporary`, `Timeout`) has
`APIStatus`'s `Status`. -/
theorem clientErrPlain_holds : clientErrPlain (sem := sem) := by
  intro ii hc
  have ht := ((hc.2 ii rfl).2).2
  simp only [clientErrTys, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ht | ht | ht | ht <;> rw [ht] <;> go_type_set

/-- **An error `IsTooLargeResourceVersion` does not recognize**: seen by it as a view (`apiErrAt`)
whose answer is `false`. -/
def notTooLarge (err : GoInterface) : IProp GF :=
  iprop(∃ w, apierrors.apiErrAt err w ∗ ⌜apierrors.tooLargeV w = false⌝)

instance notTooLarge_persistent (err : GoInterface) : Persistent (notTooLarge (GF := GF) err) := by
  unfold notTooLarge; infer_instance

/-- **`errOut(err)` is `y`** (see the file header; stage 7e-4: a too-large error, `ETooLarge`; an
`EOther` error is no too-large one, `notTooLarge`). -/
def errIs (err : GoInterface) (y : Output) : IProp GF :=
  iprop((∃ k rv, storageErrIs err (W64 1) k rv ∗ ⌜y = errOutL (W64 1) k rv⌝) ∨
    (∃ k rv, storageErrIs err (W64 2) k rv ∗ ⌜y = errOutL (W64 2) k rv⌝) ∨
    (∃ k m, invalidErrMsg err k m ∗ ⌜y = invalidOutL k m⌝) ∨
    (apierrors.tooLargeErrIs err ∗ ⌜y = tooLargeL⌝) ∨
    ((globalAddr github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.errDeleteRejected ↦□ err ∨
        globalAddr github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.errUpdateRejected ↦□ err) ∗
      ⌜y = rejectedL⌝) ∨
    (⌜y = otherL⌝ ∗ notTooLarge err ∗ ∃ eD eU : GoInterface,
      globalAddr github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.errDeleteRejected ↦□ eD ∗
      globalAddr github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.errUpdateRejected ↦□ eU ∗
      ⌜ErrOther eD eU err⌝))

instance errIs_persistent (err : GoInterface) (y : Output) : Persistent (errIs (GF := GF) err y) := by
  unfold errIs storageErrIs; infer_instance

/-- **A client's error is not the driver's** (see the file header): not the sentinels `errors.New`
made at `lD` and `lU` (their cells hold the driver's messages, none among the client's), not a
`*StorageError` (a leaf error, `*StorageError` has `Unwrap`: `storageErrTyOk`), and a pointer if
it is an `*errorString` (`errCellOk_ptr`). -/
theorem clientErr_other (hse : storageErrTyOk) (err : GoInterface) (lD lU : Loc)
    (hn : err ≠ GoInterface.nil) (hc : clientErr err) :
    go_etcd_io.etcd.cache.v3.errCellOk err ⊢
      EtcdGrove.errStrCell lD go!"k8setcd3: deletion rejected" -∗
      EtcdGrove.errStrCell lU go!"k8setcd3: update rejected" -∗
      (⌜ErrOther
        (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #lD)
        (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #lU)
        err⌝ : IProp GF) := by
  cases err with
  | nil => exact absurd rfl hn
  | ok ii =>
  iintro #Hcl #HD #HU
  iunfold EtcdGrove.errStrCell at HD HU
  ihave %HnD := go_etcd_io.etcd.cache.v3.errCellOk_ne _ lD _
    (by unfold go_etcd_io.etcd.cache.v3.clientErrMsgs; decide) $$ Hcl HD
  ihave %HnU := go_etcd_io.etcd.cache.v3.errCellOk_ne _ lU _
    (by unfold go_etcd_io.etcd.cache.v3.clientErrMsgs; decide) $$ Hcl HU
  ihave %Hp := go_etcd_io.etcd.cache.v3.errCellOk_ptr ii $$ Hcl
  ipureintro
  refine ⟨HnD, HnU, ii, rfl, fun ht => ?_, Hp⟩
  have hl := ((hc.2 ii rfl).1).2.1
  rw [ht] at hl
  exact hl hse

/-- **The package's sentinels** (`drvInit`): `errDeleteRejected`'s and `errUpdateRejected`'s
values, `errors.New`'s, their cells holding the driver's messages. -/
theorem drvInit_sents :
    (github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.drvInit : IProp GF) ⊢
      ∃ lD lU : Loc,
        globalAddr github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.errDeleteRejected ↦□ sentV lD ∗
        globalAddr github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.errUpdateRejected ↦□ sentV lU ∗
        EtcdGrove.errStrCell lD go!"k8setcd3: deletion rejected" ∗
        EtcdGrove.errStrCell lU go!"k8setcd3: update rejected" := by
  iintro ⟨-, -, -, HD, HU⟩
  iunfold github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.errVarOk at HD
  iunfold github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.errVarOk at HU
  icases HD with ⟨%lD, HD, -, #CD⟩
  icases HU with ⟨%lU, HU, -, #CU⟩
  ihave #CD' := github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.errStrCell_of_struct lD _ $$ CD
  ihave #CU' := github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.errStrCell_of_struct lU _ $$ CU
  iexists lD, lU
  iframe HD HU
  isplitr
  · iexact CD'
  · iexact CU'

/-- The model's reflection on an `rpctypes.EtcdError` is defined (as `k8s.asModelled_etcdError`). -/
private theorem asModelled_etcdError' :
    _root_.Perennial.errors.asModelled go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty := by
  have hu : underlying go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty =
      go.GoType.StructType [go.field_decl.FieldDecl go!"code" google_golang_org.grpc.codes.Code.ty,
        go.field_decl.FieldDecl go!"desc" go.string] := by
    rw [go.is_underlying (t := go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)]
    unfold go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.underlying
      go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.fields
    rfl
  haveI : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty ↓u
      go.GoType.StructType [go.field_decl.FieldDecl go!"code" google_golang_org.grpc.codes.Code.ty,
        go.field_decl.FieldDecl go!"desc" go.string] := ⟨hu⟩
  have hm : go.layoutModelled go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty = false := by
    unfold go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty; decide
  haveI : go.NotLayoutModelled go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty := ⟨hm⟩
  refine ⟨by rw [hu]; rfl, by rw [hu]; rfl, ⟨25, by rw [hu]; rfl⟩, hm, 2, false, ?_⟩
  exact reflect.directIfaceN_struct_last (f := go.field_decl.FieldDecl go!"desc" go.string)
    (u := go.string) (k := 24) 0 (by simp) (by simp)
    (show underlying go.string = go.string from go.is_underlying) (by decide)
    (by simp [go.kindOf, List.find?, go.bool, go.int, go.int8, go.int16, go.int32, go.int64, go.uint, go.uint8, go.uint16, go.uint32, go.uint64, go.uintptr, go.float32, go.float64, go.complex64, go.complex128, go.string, «unsafe».Pointer])
    (by omega) (by omega) (by decide)

/-- The model's reflection on a `context.deadlineExceededError` (an empty struct) is defined. -/
private theorem asModelled_deadlineExceeded' :
    _root_.Perennial.errors.asModelled _root_.Perennial.context.deadlineExceededError.ty := by
  have hu : underlying _root_.Perennial.context.deadlineExceededError.ty = go.GoType.StructType [] := by
    rw [go.is_underlying (t := _root_.Perennial.context.deadlineExceededError.ty)]
    unfold _root_.Perennial.context.deadlineExceededError.underlying
      _root_.Perennial.context.deadlineExceededError.fields
    rfl
  have hm : go.layoutModelled _root_.Perennial.context.deadlineExceededError.ty = false := by
    unfold _root_.Perennial.context.deadlineExceededError.ty; decide
  refine ⟨by rw [hu]; rfl, by rw [hu]; rfl, ⟨25, by rw [hu]; rfl⟩, hm, 1, false, ?_⟩
  simp [reflect.directIfaceN, hu, hm]

/-- The model's reflection on a client error's dynamic type (one of `clientErrTys`) is defined, and
the type has a Lean representation (`*status.Error`, `*errorString`: `Loc`; `EtcdError` and
`deadlineExceededError`: their structs). -/
theorem clientErrTy_modelled (ii : GoInterfaceOk) (ht : ii.ty ∈ clientErrTys) :
    _root_.Perennial.errors.asModelled ii.ty ∧
    _root_.Perennial.errors.asTyRepr (GF := GF) k8s_io.apimachinery.pkg.api.errors.APIStatus.ty ii := by
  obtain ⟨ty, v⟩ := ii
  simp only [clientErrTys, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ht | ht | ht | ht <;> (try simp only at ht) <;> subst ht
  · exact ⟨_root_.Perennial.errors.asModelled_pointer (GF := GF) (hG := hG) _,
      _root_.Perennial.errors.asTyRepr_pointer _ _ _⟩
  · exact ⟨asModelled_etcdError',
      _root_.Perennial.errors.asTyRepr_of (W := go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError) _ _⟩
  · exact ⟨_root_.Perennial.errors.asModelled_pointer (GF := GF) (hG := hG) _,
      _root_.Perennial.errors.asTyRepr_pointer _ _ _⟩
  · exact ⟨asModelled_deadlineExceeded',
      _root_.Perennial.errors.asTyRepr_of (W := _root_.Perennial.context.deadlineExceededError) _ _⟩

/-- A client error is no too-large one (`clientErrPlain`, and `clientErr`'s leaf). -/
theorem clientErr_notTooLarge (err : GoInterface)
    (hn : err ≠ GoInterface.nil) (hc : clientErr err) : ⊢ notTooLarge (GF := GF) err := by
  cases err with
  | nil => exact absurd rfl hn
  | ok ii =>
  have hl := (hc.2 ii rfl).1
  iunfold notTooLarge
  iexists .plain
  unfold apierrors.apiErrAt
  isplitl
  · ileft; ipureintro
    have hm := clientErrTy_modelled (GF := GF) ii ((hc.2 ii rfl).2.2)
    exact Or.inr ⟨ii, rfl, clientErrPlain_holds ii hc, ⟨hl.2.1, hl.2.2, hl.1⟩, hm.1, hm.2⟩
  · ipureintro; rfl

/-- **A client's error has the `.plain` view** (K10-35, the body of `clientErr_notTooLarge`): a non-nil leaf of
one of `clientErrTys`, none an `APIStatus`. -/
theorem clientErr_plain (err : GoInterface)
    (hn : err ≠ GoInterface.nil) (hc : clientErr err) : ⊢ apierrors.apiErrAt (GF := GF) err .plain := by
  cases err with
  | nil => exact absurd rfl hn
  | ok ii =>
  have hl := (hc.2 ii rfl).1
  unfold apierrors.apiErrAt
  ileft; ipureintro
  have hm := clientErrTy_modelled (GF := GF) ii ((hc.2 ii rfl).2.2)
  exact Or.inr ⟨ii, rfl, clientErrPlain_holds ii hc, ⟨hl.2.1, hl.2.2, hl.1⟩, hm.1, hm.2⟩

/-- **The kubernetes client's error has the `.plain` view** (K10-35). -/
theorem kClientErr_plain (err : GoInterface) :
    kClientErr (GF := GF) err ⊢ apierrors.apiErrAt err .plain := by
  iunfold kClientErr
  iintro ⟨%h, -, -⟩
  iapply clientErr_plain err h.1 h.2

/-- **The driver's error of unknown outcome has the `.plain` view** (K10-35, K10-34's sub-task 1): the client's
(`clientErr_plain`); the driver's transformer never fails and its codec has no error. -/
theorem unkErr_plain (c : StoreCfg GF DObj) (hc : c.S = driverSpec) (err : GoInterface) :
    unkErr c err ⊢ apierrors.apiErrAt err .plain := by
  iintro #Hu
  iunfold unkErr at Hu
  icases Hu with ⟨%Hne, (⟨%Hc, -, -⟩ | %Hie)⟩
  · iapply clientErr_plain err Hne Hc
  · exfalso
    rcases Hie with ⟨ie, -, ht⟩ | he
    · rw [hc] at ht; exact ht.elim
    · rw [hc] at he; exact he.elim

/-- **`IsResourceExpired`'s answer on a view** (`IsResourceExpired.spec`'s post): whether a `.status` view's reason
is `Expired`; `false` on `.plain`. -/
def expiredV : apierrors.ApiErrView → Bool
  | .status st _ => decide (st.Reason' = go!"Expired")
  | .plain => false

/-- **`compacted`'s answer on an error is `b`** (K10-35, the error half of `rawCompOk`; persistent): `nil` and
`false`, or an error with a view `w` (so one `apierrors`' checks may read, and not a typed-nil pointer) on which
`IsResourceExpired` answers `b`. -/
def errCompOk (err : GoInterface) (b : Bool) : IProp GF :=
  iprop(⌜err = GoInterface.nil ∧ b = false⌝ ∨ ∃ w, apierrors.apiErrAt err w ∗ ⌜b = expiredV w⌝)

instance errCompOk_persistent (err : GoInterface) (b : Bool) : Persistent (errCompOk (GF := GF) err b) := by
  unfold errCompOk; infer_instance

/-- A `.plain` error's answer is `false`. -/
theorem errCompOk_plain (err : GoInterface) :
    apierrors.apiErrAt (GF := GF) err .plain ⊢ errCompOk err false := by
  iintro #H
  iunfold errCompOk
  iright; iexists .plain; iframe H; ipureintro; rfl

/-- **`compacted`'s answer on a call's output, with its provenance** (K10-36; persistent): `compacted` answers
`b` on the `Raw`'s error (`errCompOk`), and `b` is `true` only on a read at an explicit old revision
(`pastReadPubL`) or a pinned one (`pinnedReadL`), or (a list at revision 0 only) `QL` fired at a state whose
revision is at least `2 ^ 63`, which a caller's `QL` excludes (`callD`'s `kvRoom`). -/
def callCompOk (x : Input) (QL : w64 → KVState → IProp GF) (y : Output) : IProp GF :=
  iprop(∃ b, errCompOk y.Raw'.Err' b ∗ (⌜b = true → pastReadPubL x = true ∨ pinnedReadL x = true⌝ ∨
    ⌜x.Kind' = W64 4⌝ ∗ ∃ (R : w64) (σ : KVState), □ QL R σ ∗ ⌜2 ^ 63 ≤ σ.rev⌝))

instance callCompOk_persistent (x : Input) (QL : w64 → KVState → IProp GF) (y : Output) :
    Persistent (callCompOk (GF := GF) x QL y) := by
  unfold callCompOk; infer_instance

/-- An output whose `Raw` error is `.plain` answers `false`. -/
theorem callCompOk_plain (x : Input) (QL : w64 → KVState → IProp GF) (y : Output) :
    apierrors.apiErrAt (GF := GF) y.Raw'.Err' .plain ⊢ callCompOk x QL y := by
  iintro #H
  iunfold callCompOk
  iexists false
  isplitl
  · iapply errCompOk_plain $$ H
  ileft; ipureintro; intro h; cases h

/-- A list whose revision `listRevL` is not 0 reads at an explicit old revision (Exact: the parsed minimum) or is
paged (legacy, a positive limit). -/
theorem listRev_ne0_prov (x : Input) (h4 : x.Kind' = W64 4) (n : w64) (hn : parseRVD x.MinRV' = some n)
    (h : listRevL (matchOptL x) x.Recursive' x.Limit' n ≠ W64 0) :
    pastReadPubL x = true ∨ pinnedReadL x = true := by
  unfold listRevL at h
  by_cases h1 : matchOptL x = go!"Exact"
  · rw [if_pos h1] at h
    left
    have hm : x.Match' = W64 2 := by
      unfold matchOptL at h1
      by_cases ha : x.Match' = W64 1
      · rw [if_pos ha] at h1; simp at h1
      · rw [if_neg ha] at h1
        by_cases hb : x.Match' = W64 2
        · exact hb
        · rw [if_neg hb] at h1; simp at h1
    have hmin : x.MinRV' ≠ [] := by
      intro he; rw [he] at hn; simp [parseRVD] at hn; exact h hn.symm
    simp [pastReadPubL, hn, h4, pastReadL, hmin, hm]
    exact h
  · rw [if_neg h1] at h
    by_cases h2 : matchOptL x = [] ∧ x.Recursive' = true ∧ 0 < sint.Z x.Limit' ∧ 0 < uint.Z n
    · right; simp [pinnedReadL, h4, h2.2.2.1]
    · rw [if_neg h2] at h; exact absurd rfl h

/-- At revision 0, a compacted read's state has a revision of at least `2 ^ 63` (`rangeRev(σ.rev, 0) = σ.rev`). -/
theorem compRead0_big (σrev : Nat) (crev : Int)
    (h : crev ≤ (σrev : Int) ∧ sint.Z (mvcc.rangeRev (W64 (σrev : Int)) (W64 0)) < crev) : 2 ^ 63 ≤ σrev := by
  obtain ⟨h1, h2⟩ := h
  rw [show mvcc.rangeRev (W64 (σrev : Int)) (W64 0) = W64 (σrev : Int) by
    unfold mvcc.rangeRev; rw [if_pos (by word)]] at h2
  rcases Nat.lt_or_ge σrev (2 ^ 63) with hlt | hge
  · have : sint.Z (W64 (σrev : Int)) = (σrev : Int) := by word
    omega
  · exact hge

/-- **A list's error answers with its provenance** (K10-36, `call.specG`'s list arm): the client's error, `.plain`
(`false`); the 410 `*StatusError`, `true`, from a compacted read (`compRead`: at a revision `listRevL` other than 0,
an explicit old or paged read, `listRev_ne0_prov`; at 0, a state of revision at least `2 ^ 63`) or a later page
(a positive limit: pinned). -/
theorem listErr_comp (c : StoreCfg GF DObj) (hc : c.S = driverSpec) (x : Input) (h4 : x.Kind' = W64 4)
    (n : w64) (hn : parseRVD x.MinRV' = some n) (QL : w64 → KVState → IProp GF) (y : Output) :
    listErr c y.Raw'.Err' ∗
      listErrSrc y.Raw'.Err' (listRevL (matchOptL x) x.Recursive' x.Limit' n) x.Limit' QL ⊢
      callCompOk x QL y := by
  iintro ⟨#He, #Hs⟩
  iunfold listErr at He
  icases He with (#Hu | ⟨%st, #Hw, %Hst⟩)
  · iapply callCompOk_plain; iapply unkErr_plain c hc $$ Hu
  iunfold listErrSrc at Hs
  icases Hs with (#Hk | #Hc | %hl)
  · iapply callCompOk_plain; iapply kClientErr_plain $$ Hk
  · iunfold compRead at Hc
    icases Hc with ⟨%R, %σ, %crev, #HQ, %hcr⟩
    iunfold callCompOk
    iexists true
    isplitl
    · iunfold errCompOk; iright; iexists (.status st []); iframe Hw; ipureintro; simp [expiredV, Hst.1]
    by_cases hR0 : listRevL (matchOptL x) x.Recursive' x.Limit' n = W64 0
    · iright
      isplitr
      · ipureintro; exact h4
      iexists R, σ
      iframe HQ
      ipureintro
      rw [hR0] at hcr
      exact compRead0_big σ.rev crev ⟨hcr.1, hcr.2.2⟩
    · ileft; ipureintro; intro _; exact listRev_ne0_prov x h4 n hn hR0
  · iunfold callCompOk
    iexists true
    isplitl
    · iunfold errCompOk; iright; iexists (.status st []); iframe Hw; ipureintro; simp [expiredV, Hst.1]
    ileft; ipureintro; intro _; right; simp [pinnedReadL, h4, hl]

/-- **`compacted`'s answer with its provenance** (K10-38): `callCompOk` without the list-at-revision-0 disjunct,
which a caller whose `QL` bounds the revision below `2 ^ 63` excludes (`callCompOk_room`): `callD.spec`'s post. -/
def callCompP (x : Input) (y : Output) : IProp GF :=
  iprop(∃ b, errCompOk y.Raw'.Err' b ∗ ⌜b = true → pastReadPubL x = true ∨ pinnedReadL x = true⌝)

instance callCompP_persistent (x : Input) (y : Output) : Persistent (callCompP (GF := GF) x y) := by
  unfold callCompP; infer_instance

theorem callCompOk_room (x : Input) (QL : w64 → KVState → IProp GF) (y : Output)
    (hr : ∀ R σ, QL R σ ⊢ ⌜σ.rev < 2 ^ 63⌝) : callCompOk x QL y ⊢ callCompP x y := by
  iunfold callCompOk
  iintro ⟨%b, #He, #Hp⟩
  iunfold callCompP
  iexists b
  iframe He
  icases Hp with (%h | ⟨%h4, %R, %σ, #HQ, %hb⟩)
  · ipureintro; exact h
  · ihave %hr' := hr R σ $$ HQ
    ipureintro; omega

/-- **An error of the store whose outcome is unknown is `EOther`** (see the file header): the
client's (`clientErrPlain_holds`), not an `InternalError` (the driver's transformer never
fails: `trErr` is `False`) nor the codec's (none). -/
theorem unkErr_errIs (hse : storageErrTyOk) (c : StoreCfg GF DObj)
    (hc : c.S = driverSpec) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 ∗
      unkErr c err ⊢ errIs err otherL := by
  iintro ⟨#Hpkg, #Hu⟩
  ihave #Hi : (github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.drvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  ihave ⟨%lD, %lU, #HD, #HU, #CD, #CU⟩ := drvInit_sents $$ Hi
  iunfold unkErr at Hu
  icases Hu with ⟨%Hne, (⟨%Hc, -, #Hcl⟩ | %Hie)⟩
  · iunfold errIs
    iright; iright; iright; iright; iright
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply clientErr_notTooLarge err Hne Hc
    iexists _, _
    iframe HD HU
    iapply clientErr_other hse err lD lU Hne Hc $$ Hcl CD CU
  · exfalso
    rcases Hie with ⟨ie, -, ht⟩ | he
    · rw [hc] at ht; exact ht.elim
    · rw [hc] at he; exact he.elim

/-- **A list's error is `EOther`** (`listErr`): the client's (`unkErr_errIs`), or the 410
`*StatusError` `interpretListError` makes, with no causes (so no too-large one), not a sentinel. -/
theorem listErr_errIs (hse : storageErrTyOk) (c : StoreCfg GF DObj)
    (hc : c.S = driverSpec) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 ∗
      listErr c err ⊢ errIs err otherL := by
  iintro ⟨#Hpkg, #He⟩
  iunfold listErr at He
  icases He with (#Hu | ⟨%st, #Hw, %Hst⟩)
  · iapply unkErr_errIs hse c hc err
    iframe #
  ihave #Hi : (github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.drvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  ihave ⟨%lD, %lU, #HD, #HU, -, -⟩ := drvInit_sents $$ Hi
  iunfold errIs
  iright; iright; iright; iright; iright
  isplitr
  · ipureintro; rfl
  isplitr
  · iunfold notTooLarge
    iexists (apierrors.ApiErrView.status st [])
    isplitr
    · iexact Hw
    ipureintro
    simp [apierrors.tooLargeV, apierrors.causeIn]
  iexists _, _
  iframe HD HU
  iunfold apierrors.apiErrAt at Hw
  icases Hw with ⟨%l, %hl, -⟩
  ipureintro
  subst hl
  have hne : k8s_io.apimachinery.pkg.api.errors.StatusError.ty ≠ _root_.Perennial.errors.errorString.ty := by
    intro ht
    unfold k8s_io.apimachinery.pkg.api.errors.StatusError.ty _root_.Perennial.errors.errorString.ty at ht
    simp only [go.GoType.Named.injEq] at ht
    exact absurd ht.1 (by decide)
  refine ⟨?_, ?_, _, rfl, ?_, ?_⟩
  · simp [interface.mkOk, hne]
  · simp [interface.mkOk, hne]
  · intro ht
    simp only [seTy, go.GoType.PointerType.injEq] at ht
    unfold k8s_io.apimachinery.pkg.api.errors.StatusError.ty k8s_io.apiserver.pkg.storage.StorageError.ty at ht
    simp only [go.GoType.Named.injEq] at ht
    exact absurd ht.1 (by decide)
  · intro ht
    simp only [go.GoType.PointerType.injEq] at ht
    exact absurd ht hne

/-- A sentinel (`errors.New`'s `*errorString`) is seen as a plain error: no `APIStatus`, a leaf
(its method set is `Error` only). -/
theorem sentV_plain [_root_.Perennial.errors.Assumptions]
    [k8s_io.apimachinery.pkg.api.errors.Assumptions] (l : Loc) :
    ⊢ apierrors.apiErrAt (GF := GF) (sentV l) .plain := by
  have hU := go.method_set_is
    (t := go.GoType.PointerType _root_.Perennial.errors.errorString.ty) go!"Unwrap"
  have hA := go.method_set_is
    (t := go.GoType.PointerType _root_.Perennial.errors.errorString.ty) go!"As"
  simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at hU hA
  unfold apierrors.apiErrAt
  ileft; ipureintro
  refine Or.inr ⟨_, rfl, ?_, ⟨?_, ?_, ?_⟩, _root_.Perennial.errors.asModelled_pointer (GF := GF) (hG := hG) _,
    _root_.Perennial.errors.asTyRepr_pointer _ _ _⟩
  · simp only
    go_type_set
  all_goals simp only [hU, hA, ne_eq, reduceCtorEq, not_false_eq_true]

/-- **Answers `call` places**: not the error of a resource version set on a create (the driver
sets none). A `Get`'s too-large minimum resource version (stage 7b) is placed as `EOther`. -/
def NoOddErr {E : Type} : KResp DObj E → Prop
  | .err .rvSetOnCreate => False
  | _ => True

/-- The model's output of a store answer without the odd error is no `EOther` (K10-35's finding). -/
theorem outOf_ne_otherL {E : Type} (r : KResp DObj E) (h : NoOddErr r) : outOf r ≠ otherL := by
  cases r with
  | obj o rv => simp [outOf, objOutL, otherL, errOutL]
  | zero => simp [outOf, zeroOutL, otherL, errOutL]
  | err e =>
    cases e <;> simp_all [outOf, NoOddErr, otherL, errOutL, invalidOutL, tooLargeL, rejectedL]

/-- **`call`'s output of the store's answer** (see the file header): an error `errOut` places as
the answer's `outOf`, or the object `out` points to, whose `objOut` is it (k8s 7g step 5: a
rejection's error is the callback's, `eR`; the object is never `Annotated`). -/
theorem respIs_call {E : Type} [KUserErr E] (c : StoreCfg GF DObj) (hc : c.S = driverSpec)
    (r : KResp DObj E) (err out eD eU : GoInterface) (hodd : NoOddErr r)
    (hu : ∀ e err', r = .err (.user e) → KUserErr.is e err' → err' = eD ∨ err' = eU)
    (eR : GoInterface) (hR : ∀ e err', r = .err (.user e) → KUserErr.is e err' → err' = eR) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 ∗
      globalAddr github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.errDeleteRejected ↦□ eD ∗
      globalAddr github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.errUpdateRejected ↦□ eU ∗
      respIs c r err out ⊢
      (⌜err ≠ GoInterface.nil⌝ ∗ errIs err (outOf r) ∗
        ⌜(outOf r).Err' = W64 3 → err = eR⌝) ∨
      (⌜err = GoInterface.nil⌝ ∗ ∃ (p : Loc) (o : Obj),
        ⌜out = interface.mkOk (go.GoType.PointerType objTyD) #p ∧ objOutL o = outOf r ∧
          o.Annotated' = false⌝ ∗ p ↦ o) := by
  iintro ⟨#Hpkg, #HD, #HU, Hr⟩
  cases r with
  | obj o rv =>
    unfold respIs
    rw [hc]
    icases Hr with ⟨%He, Hout⟩
    unfold driverSpec objAtD
    icases Hout with ⟨%p, %n, %Hp, Hp⟩
    obtain ⟨hout, -, hn⟩ := Hp
    have hn' : n = W64 (rv : Int) := (rvStr_inj hn).symm
    subst hn'
    iright
    isplitr
    · ipureintro; exact He
    iexists p, _
    iframe Hp
    ipureintro
    exact ⟨hout, rfl, rfl⟩
  | zero =>
    unfold respIs
    rw [hc]
    icases Hr with ⟨%He, Hout⟩
    unfold driverSpec objAtD
    icases Hout with ⟨%p, %n, %Hp, Hp⟩
    obtain ⟨hout, -, hn⟩ := Hp
    have hn' : n = 0 := rvStr_nil n hn.symm
    subst hn'
    iright
    isplitr
    · ipureintro; exact He
    iexists p, _
    iframe Hp
    ipureintro
    exact ⟨hout, rfl, rfl⟩
  | err e =>
    cases e with
    | notFound k rv =>
      unfold respIs
      icases Hr with ⟨Hse, -⟩
      iunfold storageErrIs at Hse
      icases Hse with ⟨%p, %He, #Hp⟩
      ileft
      isplitr
      · ipureintro; rw [He]; nofun
      isplitl
      iunfold errIs
      ileft
      iexists k, _
      isplitl
      · iunfold storageErrIs
        iexists p
        iframe Hp
        ipureintro; exact He
      ipureintro; rfl
      ipureintro; intro h; simp [outOf, errOutL, invalidOutL, tooLargeL] at h
    | keyExists k =>
      unfold respIs
      icases Hr with ⟨Hse, -⟩
      iunfold storageErrIs at Hse
      icases Hse with ⟨%p, %He, #Hp⟩
      ileft
      isplitr
      · ipureintro; rw [He]; nofun
      isplitl
      iunfold errIs
      iright; ileft
      iexists k, _
      isplitl
      · iunfold storageErrIs
        iexists p
        iframe Hp
        ipureintro; exact He
      ipureintro; rfl
      ipureintro; intro h; simp [outOf, errOutL, invalidOutL, tooLargeL] at h
    | user e =>
      unfold respIs
      icases Hr with ⟨%He, -⟩
      ileft
      isplitr
      · ipureintro; exact He.1
      isplitl
      iunfold errIs
      iright; iright; iright; iright; ileft
      isplitl
      · rcases hu e err rfl He.2 with h | h
        · rw [h]; ileft; iexact HD
        · rw [h]; iright; iexact HU
      ipureintro; rfl
      ipureintro; intro _; exact hR e err rfl He.2
    | rvSetOnCreate => exact hodd.elim
    | invalidObj k m =>
      unfold respIs
      icases Hr with ⟨#Hse, -⟩
      ihave %Hne : ⌜err ≠ GoInterface.nil⌝ $$ [Hse]
      · iunfold invalidErrMsg at Hse
        icases Hse with ⟨%l, %e, %He, -⟩
        ipureintro; rw [He]; nofun
      ileft
      isplitr
      · ipureintro; exact Hne
      isplitl
      iunfold errIs
      iright; iright; ileft
      iexists k, m
      iframe Hse
      ipureintro; rfl
      ipureintro; intro h; simp [outOf, errOutL, invalidOutL, tooLargeL] at h
    | tooLarge _ _ =>
      unfold respIs
      icases Hr with ⟨#Ht, -⟩
      ihave %Hp := apierrors.tooLargeErrIs_ptr err $$ Ht
      ileft
      isplitr
      · ipureintro; obtain ⟨l, rfl⟩ := Hp; nofun
      isplitl
      iunfold errIs
      iright; iright; iright; ileft
      iframe Ht
      ipureintro; rfl
      ipureintro; intro h; simp [outOf, errOutL, invalidOutL, tooLargeL] at h

theorem create_noOdd {E : Type} (s : KSt DObj) (k : GoString) (o : DObj) :
    NoOddErr (s.create (E := E) k o 0).2 := by
  unfold KSt.create
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  split <;> trivial

theorem get_noOdd {E : Type} (s : KSt DObj) (k : GoString) (n : Nat) (ign : Bool) :
    NoOddErr (s.get (E := E) k n ign) := by
  unfold KSt.get
  repeat' split
  all_goals trivial

theorem delete_noOdd (s : KSt DObj) (k : GoString) (pre : KPreF DObj) (eD : GoInterface)
    (b : Bool) (r : GoString) : NoOddErr (s.delete k pre (rejD eD b r)).2 := by
  unfold KSt.delete
  repeat' split
  all_goals trivial

theorem update_noOdd (s : KSt DObj) (k : GoString) (ign : Bool) (pre : KPreF DObj)
    (eU : GoInterface) (x : Input) : NoOddErr (s.update k ign dzero pre (updD eU x)).2 := by
  unfold KSt.update
  repeat' split
  all_goals trivial

/-- A `Delete`'s callback error is `errDeleteRejected`'s value. -/
theorem delete_user (s : KSt DObj) (k : GoString) (pre : KPreF DObj) (eD : GoInterface)
    (b : Bool) (r : GoString) (e : GoInterface)
    (h : (s.delete k pre (rejD eD b r)).2 = .err (.user e)) :
    e = eD := by
  unfold KSt.delete at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  rename_i he
  simp only [KResp.err.injEq, KErr.user.injEq] at h
  subst h
  unfold rejD at he
  split at he <;> simp_all

/-- An update's callback error is `errUpdateRejected`'s value. -/
theorem update_user (s : KSt DObj) (k : GoString) (ign : Bool) (pre : KPreF DObj)
    (eU : GoInterface) (x : Input) (e : GoInterface)
    (h : (s.update k ign dzero pre (updD eU x)).2 = .err (.user e)) :
    e = eU := by
  unfold KSt.update at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  rename_i he
  simp only [KResp.err.injEq, KErr.user.injEq] at h
  subst h
  unfold updD at he
  split at he <;> simp_all

/-- The store's step for a `Create` of `x`. -/
abbrev createStep (x : Input) : KSt DObj → KSt DObj :=
  fun s => (s.create (E := Empty) (mkeyL x.Key') (mkObj x) 0).1

/-- **What `call` needs for the input `x`** (by its kind): a `Create`'s one-shot updates, a
`Delete`'s or `GuaranteedUpdate`'s token and persistent updates, a `Get`'s maker of read
updates. -/
def callPre (c : StoreCfg GF DObj) (eD eU : GoInterface) (x : Input) (W : IProp GF)
    (Φ : KVState → IProp GF) (Q : w64 → w64 → KVState → IProp GF) : IProp GF :=
  if x.Kind' = W64 0 then iprop([∧list] sv ∈ c.K.kvs, k8sAu1 sv c (createStep x) Φ)
  else if x.Kind' = W64 1 then
    iprop(W ∗ [∗list] sv ∈ c.K.kvs,
      k8sAuRW sv c (delStep (mkeyL x.Key') (preD x) (rejD eD x.HasReject' x.Reject')) W Φ)
  else if x.Kind' = W64 2 then
    iprop(W ∗ [∗list] sv ∈ c.K.kvs,
      k8sAuRW sv c
        (updStep (mkeyL x.Key') x.IgnoreNotFound' dzero (preD x) (updD eU x)) W Φ)
  else iprop(∀ R m, |==> □ [∧list] sv ∈ c.K.kvs,
    ⌜Q R m = fun _ => iprop(True)⌝ ∨ kvReadAu sv (Q R m))

/-- **What `call` needs for the input `x`, over any update families** (`call.specG`): `callPre`'s shape,
with the caller's update at each member an abstract `UC γv` (a `Create`'s, one-shot), `UD γv` (a
`Delete`'s) or `UU γv` (a `GuaranteedUpdate`'s); a `Get`'s maker of read updates as `callPre`'s. In process
the families are `k8sAu1`/`k8sAuRW` (`callPre_eq`); on the shared KV `k8s_dist.k8sAu1D`/`k8sAuRWD`. -/
def callPreG (c : StoreCfg GF DObj) (x : Input) (W : IProp GF) (Q : w64 → w64 → KVState → IProp GF)
    (UC UD UU : KVNames → IProp GF) : IProp GF :=
  if x.Kind' = W64 0 then iprop([∧list] sv ∈ c.K.kvs, UC sv)
  else if x.Kind' = W64 1 then iprop(W ∗ [∗list] sv ∈ c.K.kvs, UD sv)
  else if x.Kind' = W64 2 then iprop(W ∗ [∗list] sv ∈ c.K.kvs, UU sv)
  else iprop(∀ R m, |==> □ [∧list] sv ∈ c.K.kvs,
    ⌜Q R m = fun _ => iprop(True)⌝ ∨ kvReadAu sv (Q R m))

/-- `callPre` is `callPreG` at the in-process families. -/
theorem callPre_eq (c : StoreCfg GF DObj) (eD eU : GoInterface) (x : Input) (W : IProp GF)
    (Φ : KVState → IProp GF) (Q : w64 → w64 → KVState → IProp GF) :
    callPre c eD eU x W Φ Q = callPreG c x W Q (fun sv => k8sAu1 sv c (createStep x) Φ)
      (fun sv => k8sAuRW sv c (delStep (mkeyL x.Key') (preD x) (rejD eD x.HasReject' x.Reject')) W Φ)
      (fun sv => k8sAuRW sv c
        (updStep (mkeyL x.Key') x.IgnoreNotFound' dzero (preD x) (updD eU x)) W Φ) := rfl

/-- **What the caller learns at the state `σ` the answer comes from**: its update's result (a
write), or the read's (a `Get`, at `σ`'s revision and the key's mod revision). -/
def callAt (x : Input) (Φ : KVState → IProp GF) (Q : w64 → w64 → KVState → IProp GF)
    (σ : KVState) : IProp GF :=
  if x.Kind' = W64 0 ∨ x.Kind' = W64 1 ∨ x.Kind' = W64 2 then Φ σ
  else iprop(□ Q (W64 (σ.rev : Int)) (kubernetes.modAt (mkeyL x.Key') σ) σ)

/-- **What `call` needs for a list** (stage 7e-4; `store.GetList.spec`'s updates): the maker of the
first page's read updates `QL R` for the revision the client prophesies, and, from a first page's
result, its later pages' `PL σ`. -/
def listPre (c : StoreCfg GF DObj) (QL : w64 → KVState → IProp GF)
    (PL : KVState → KVState → IProp GF) : IProp GF :=
  iprop((∀ R, |==> □ [∧list] sv ∈ c.K.kvs, ⌜QL R = fun _ => iprop(True)⌝ ∨ kvReadAu sv (QL R)) ∗
    (□ ∀ R σ, □ QL R σ -∗
      |==> □ [∧list] sv ∈ c.K.kvs, ⌜PL σ = fun _ => iprop(True)⌝ ∨ kvReadAu sv (PL σ)))

/-- **`call`'s output at the state `σ`** (stage 7e-4): a list's `lOut`, else the store's model's. -/
def callOut (c : StoreCfg GF DObj) (eD eU : GoInterface) (x : Input) (σ : KVState) : Output :=
  if x.Kind' = W64 4 then lOut x σ else (kStep eD eU x (c.abs σ)).2

/-- A driver object in the heap is the store's object at its resource version's string. -/
theorem objAtD_pt (p : Loc) (o : DObj) (n : w64) :
    p ↦ o.toObj n ⊢
      objAtD (GF := GF) (interface.mkOk (go.GoType.PointerType objTyD) #p) o (rvStr n) := by
  iintro H
  icases (typedPointsto_not_null_dup _ _ _) $$ H with ⟨H, %Hn⟩
  unfold objAtD
  iexists p, n
  iframe H
  ipureintro; exact ⟨rfl, Hn, rfl⟩

/-- `uidOf(u)`: the UID a `Create` draws, `u`'s two low bytes. -/
def uidOfL (u : w64) : GoString := [u.extractLsb' 8 8, u.extractLsb' 0 8]

/-- `withPre(in, uid, rv, c, hasC)`: `in`'s preconditions from the cached object `c` (if any): its
UID if `uid`, its resource version's string if `rv`. -/
def withPreL (x : Input) (uid rv : Bool) (c : Obj) (hasC : Bool) : Input :=
  if hasC then
    { x with HasPreUID' := uid, PreUID' := if uid then c.UID' else x.PreUID',
             HasPreRV' := rv, PreRV' := if rv then rvStr c.ResourceVersion' else x.PreRV' }
  else x

/-- `minRV(m, d, c, hasC, floor)`: a `Get`'s minimum resource version for the draw `m` and the
offset `d` (the comparisons unsigned, as Go's on `uint64`), a non-zero one raised to `floor`
(`flooredL`). Empty when the cached object's resource version is at least `2 ^ 62` (the driver's
bound, so that every string parses below `2 ^ 63`). -/
def minRVL (m d : w64) (c : Obj) (hasC : Bool) (f : w64) : GoString :=
  if m < 30 then []
  else if m < 45 then rvBytes 0
  else if m < 55 then rvBytes (flooredL 1 f)
  else if !hasC then []
  else if W64 (2 ^ 62) ≤ c.ResourceVersion' then []
  else if m < 84 then rvBytes (flooredL c.ResourceVersion' f)
  else if m < 98 then (if c.ResourceVersion' ≤ d then rvBytes (flooredL 1 f)
    else rvBytes (flooredL (c.ResourceVersion' - d) f))
  else rvBytes (flooredL (c.ResourceVersion' + d) f)

theorem parseRVD_rvBytes (n : w64) : parseRVD (rvBytes n) = some n := by
  have hb := bytesBE_rvBytes n
  simp only [rvBytes] at hb ⊢
  simp [parseRVD, hb]

/-- **Every string `minRV` returns parses below `2 ^ 63`** (`InOk`'s bound, from the driver's
`2 ^ 62` cut), for an offset `d` below `2 ^ 61` (the generator's are at most 200) and a floor below
`2 ^ 62`. -/
theorem minRVL_ok (m d : w64) (c : Obj) (hasC : Bool) (f : w64) (hd : uint.Z d ≤ 2 ^ 61)
    (hf : uint.Z f < 2 ^ 62) :
    ∃ k, parseRVD (minRVL m d c hasC f) = some k ∧ uint.Z k < 2 ^ 63 := by
  have hfl : ∀ r : w64, uint.Z r < 2 ^ 63 → uint.Z (flooredL r f) < 2 ^ 63 := fun r hr => by
    rcases flooredL_floor r f with h | ⟨-, h⟩
    · rw [h]; decide
    · have : uint.nat (flooredL r f) < 2 ^ 63 := by
        have : uint.nat r < 2 ^ 63 := by word
        have : uint.nat f < 2 ^ 62 := by word
        omega
      word
  unfold minRVL
  repeat' split
  all_goals first
    | exact ⟨0, rfl, by decide⟩
    | (refine ⟨_, parseRVD_rvBytes _, hfl _ ?_⟩; word)

/-- **Every string `minRV` returns is floored** (`FloorOk`: `0`, or at least the floor). -/
theorem minRVL_floor (m d : w64) (c : Obj) (hasC : Bool) (f : w64) (q : w64)
    (h : parseRVD (minRVL m d c hasC f) = some q) : q = 0 ∨ uint.nat f ≤ uint.nat q := by
  have hfl : ∀ r : w64, parseRVD (rvBytes (flooredL r f)) = some q → q = 0 ∨ uint.nat f ≤ uint.nat q :=
    fun r hr => by
      rw [parseRVD_rvBytes] at hr; cases hr
      rcases flooredL_floor r f with h | ⟨h, -⟩
      · left; exact h
      · right; exact h
  unfold minRVL at h
  repeat' split at h
  all_goals first
    | (left; cases h; rfl)
    | exact hfl _ h
    | (rw [parseRVD_rvBytes] at h; cases h; left; rfl)

/-- The cached object's revision, or `0` without one (K8-36, I2: the input revisions' bound). -/
def cRV (c : Obj) (hasC : Bool) : Nat := if hasC then uint.nat c.ResourceVersion' else 0

/-- **Every string `minRV` returns parses to at most `max(floor, cached revision) + 200`** (K8-36, I2),
for an offset `d` of at most `200` (the generator's `d + 1`, `d < 200`). -/
theorem minRVL_le (m d : w64) (c : Obj) (hasC : Bool) (f : w64) (q : w64) (hd : uint.nat d ≤ 200)
    (h : parseRVD (minRVL m d c hasC f) = some q) : uint.nat q ≤ max (uint.nat f) (cRV c hasC) + 200 := by
  have hfl : ∀ r : w64, uint.nat r ≤ max (uint.nat f) (cRV c hasC) + 200 →
      parseRVD (rvBytes (flooredL r f)) = some q → uint.nat q ≤ max (uint.nat f) (cRV c hasC) + 200 :=
    fun r hr hq => by
      rw [parseRVD_rvBytes] at hq; cases hq
      rcases flooredL_floor r f with h | ⟨-, h⟩
      · rw [h]; simp
      · omega
  unfold minRVL at h
  repeat' split at h
  all_goals first
    | (rw [parseRVD_rvBytes] at h; cases h; simp; done)
    | (refine hfl _ ?_ h; simp only [cRV, *]; word)
    | (refine hfl _ ?_ h; simp_all [cRV]; word)
    | (simp [parseRVD] at h; subst h; simp)
    | (simp [parseRVD] at h)

/-- **`withPre`'s precondition revision** (K8-36, I2): the cached object's, or the input's own. -/
theorem withPreL_pre (x : Input) (uid rv : Bool) (c : Obj) (hasC : Bool) (q : w64)
    (hh : (withPreL x uid rv c hasC).HasPreRV' = true)
    (h : parseRVD (withPreL x uid rv c hasC).PreRV' = some q) :
    (x.HasPreRV' = true ∧ parseRVD x.PreRV' = some q) ∨ uint.nat q ≤ cRV c hasC := by
  unfold withPreL at hh h
  by_cases hc : hasC = true
  · subst hc
    simp only [ite_true] at hh h
    subst hh
    simp only [ite_true, rvStr] at h
    right
    split at h
    · simp [parseRVD] at h; subst h; simp
    · rw [parseRVD_rvBytes] at h; cases h; simp [cRV]
  · simp only [hc, Bool.false_eq_true, ite_false] at hh h
    exact Or.inl ⟨hh, h⟩

/-- **The input revisions `Gen`'s helpers draw** (K8-36's plan, I2): the minimum resource version at most
`max(floor, cached revision) + 200`, the precondition's at most the cached revision; (K8-41, I2) the
precondition's string at most eight bytes (`rvStr`'s, or none). -/
def RevsFrom (f : w64) (c : Obj) (hasC : Bool) (x : Input) : Prop :=
  (∀ q, parseRVD x.MinRV' = some q → uint.nat q ≤ max (uint.nat f) (cRV c hasC) + 200) ∧
  (x.HasPreRV' = true → ∀ q, parseRVD x.PreRV' = some q → uint.nat q ≤ cRV c hasC) ∧
  x.PreRV'.length ≤ 8

/-- Every revision the answer `y` to `x` names is below `B` (the output half of `RevsBelow`'s `OpAnchors`, and
`y.RV'`; K8-41: moved here from `k8s.dist.RunStoreDefs` for `Record`, and every watch event's object but an
error's, so that it covers what `Record` caches, `lastObj`'s: neither an error nor a bad event; K8-46, ledger
2026-11-28 "`HistoryRevs` / `CheckShared`: `RevsLBelow`": the revision any error message names, `rvOfMsg`'s,
and a successful list's items as `HistoryRevs` decodes them, the revisions it records). -/
def OutRevsBelow (B : Nat) (x : Input) (y : Output) : Prop :=
  uint.nat y.RV' < B ∧
  (x.Kind' = W64 5 → y.WFailed' = false → ∀ evs, decWEventsL y.WEvents' = some evs → ∀ e ∈ evs,
    e.t ≠ 4 → uint.nat e.o.ResourceVersion' < B) ∧
  (x.Kind' ≠ W64 5 →
    uint.nat y.ErrRV' < B ∧ uint.nat y.ListRV' < B ∧
    (x.Kind' = W64 4 → y.Err' = W64 0 → ∀ os : List Obj, y.Items' = encItemsL os → ∀ o ∈ os,
      uint.nat o.ResourceVersion' < B) ∧
    (∀ o : Obj, y.ErrMsg' = preMsgL x o → (x.HasPreUID' && !decide (x.PreUID' = o.UID')) = false →
      uint.nat o.ResourceVersion' < B) ∧
    uint.nat (rvOfMsgL y.ErrMsg') < B ∧
    (x.Kind' = W64 4 → y.Err' = W64 0 → ∀ os, decItemRVsL y.Items' = some os → ∀ o ∈ os,
      uint.nat o.ResourceVersion' < B))

/-- Every revision the input `x` names is below `B` (the input half of `RevsBelow`'s `OpAnchors`). -/
def InRevsBelow (B : Nat) (x : Input) (y : Output) : Prop :=
  ((x.Kind' = W64 5 ∨ y.Err' ≠ W64 6) → ∀ r, parseRVD x.MinRV' = some r → uint.nat r < B) ∧
  (∀ r, x.HasPreRV' = true → parseRVD x.PreRV' = some r → uint.nat r < B)

/-- **`Gen`'s input revisions** (K8-41, I2): from `RevsFrom` and the cached object's revision below `B` (the
cache's bound), every revision the input names is below `max(floor, B) + 201`. -/
theorem inRevsBelow_of_revsFrom (f : w64) (c : Obj) (hasC : Bool) (B : Nat) (x : Input)
    (hc : hasC = true → uint.nat c.ResourceVersion' < B) (hr : RevsFrom f c hasC x) (y : Output) :
    InRevsBelow (max (uint.nat f) B + 201) x y := by
  have hcr : cRV c hasC ≤ B := by
    cases hasC
    · simp [cRV]
    · simp only [cRV, ite_true]; exact Nat.le_of_lt (hc rfl)
  have hm : max (uint.nat f) (cRV c hasC) ≤ max (uint.nat f) B :=
    Nat.max_le.2 ⟨Nat.le_max_left _ _, Nat.le_trans hcr (Nat.le_max_right _ _)⟩
  have hb : B ≤ max (uint.nat f) B := Nat.le_max_right _ _
  refine ⟨fun _ r h => ?_, fun r hh h => ?_⟩
  · have := hr.1 r h; omega
  · have := hr.2.1 hh r h; omega

/-- The empty resource version parses to `0`, below any bound. -/
theorem parseRVD_nil_le {q : w64} (B : Nat) (h : parseRVD [] = some q) : uint.nat q ≤ B := by
  simp [parseRVD] at h; subst h; simp

/-- The cached object's resource version string parses to at most the cached revision. -/
theorem parseRVD_rvStr_le (c : Obj) {q : w64} (h : parseRVD (rvStr c.ResourceVersion') = some q) :
    uint.nat q ≤ cRV c true := by
  simp only [rvStr] at h
  split at h
  · simp [parseRVD] at h; subst h; simp
  · rw [parseRVD_rvBytes] at h; cases h; simp [cRV]

/-- **`RevsFrom` of a record without a minimum resource version** whose precondition string is empty or
the cached object's (`genFrom`'s create, delete and update). -/
theorem revsFrom_lit (f : w64) (c : Obj) (hasC : Bool) (x : Input) (hm : x.MinRV' = [])
    (hp : x.HasPreRV' = true → ∀ q, parseRVD x.PreRV' = some q → uint.nat q ≤ cRV c hasC)
    (hl : x.PreRV'.length ≤ 8) : RevsFrom f c hasC x :=
  ⟨fun q hq => parseRVD_nil_le _ (hm ▸ hq), hp, hl⟩

/-- `rvStr`'s string is at most eight bytes. -/
theorem rvStr_length (n : w64) : (rvStr n).length ≤ 8 := by
  unfold rvStr; split <;> simp [rvBytes]

/-- `withPre` keeps a precondition string of at most eight bytes. -/
theorem withPreL_preLen (x : Input) (uid rv : Bool) (c : Obj) (hasC : Bool) (hl : x.PreRV'.length ≤ 8) :
    (withPreL x uid rv c hasC).PreRV'.length ≤ 8 := by
  unfold withPreL; split
  · simp only []; split
    · exact rvStr_length _
    · exact hl
  · exact hl

/-- `floored` keeps a revision at most `B + 200` at most `max(floor, B) + 200` (I2: `genWatchFrom`). -/
theorem flooredL_leB (r f : w64) (B : Nat) (hr : uint.nat r ≤ B + 200) :
    uint.nat (flooredL r f) ≤ max (uint.nat f) B + 200 := by
  unfold flooredL; split
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _)
  · exact Nat.le_trans hr (Nat.add_le_add_right (Nat.le_max_right _ _) _)

/-- `withPre` keeps `RevsFrom`'s precondition half (with the input's own). -/
theorem withPreL_revsPre (x : Input) (uid rv : Bool) (c : Obj) (hasC : Bool)
    (hx : x.HasPreRV' = true → ∀ q, parseRVD x.PreRV' = some q → uint.nat q ≤ cRV c hasC) :
    (withPreL x uid rv c hasC).HasPreRV' = true →
      ∀ q, parseRVD (withPreL x uid rv c hasC).PreRV' = some q → uint.nat q ≤ cRV c hasC := by
  intro hh q h
  rcases withPreL_pre x uid rv c hasC q hh h with ⟨h1, h2⟩ | h
  · exact hx h1 q h2
  · exact h

/-- `Apply`'s input (`lintest`'s `inOk`): a boxed `Input` `Gen` may return, its resource version
floored at `f` (k8s 7g, D7g-1: `Gen`'s post), with its cached object one of the store `c`
(`cachedIn`). -/
def kInOk (c : StoreCfg GF DObj) (f : w64) (i : GoInterface) : IProp GF :=
  iprop(∃ x, ⌜i = boxIn x ∧ GenInA x ∧ FloorOk f x⌝ ∗ cachedIn c x)

instance kInOk_persistent (c : StoreCfg GF DObj) (f : w64) (i : GoInterface) :
    Persistent (kInOk (GF := GF) c f i) := by
  unfold kInOk; infer_instance

/-- A workload key is one the store takes, under the driver's prefixes, and fits an object. -/
theorem genIn_ok (x : Input) (hx : GenIn x) :
    InOk x ∧ prepareKeyM go!"/objs" (storeKeyL x.Key') false = some (storeKeyL x.Key') ∧
      go!"/registry" ++ storeKeyL x.Key' = mkeyL x.Key' := by
  refine ⟨hx.1, ?_, rfl⟩
  have hk := hx.1.1
  simp only [wkKeysL, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with h | h | h | h <;> (rw [h]; decide)

/-- An answer `call` places is never `EOther`, but a too-large minimum resource version. -/
theorem outOf_err {E : Type} (r : KResp DObj E) (h : NoOddErr r)
    (ht : ∀ a b, r ≠ .err (.tooLarge a b)) : (outOf r).Err' ≠ W64 4 := by
  cases r with
  | obj o rv => simp [outOf, objOutL]
  | zero => simp [outOf, zeroOutL, errOutL]
  | err e =>
    cases e with
    | notFound k rv => simp [outOf, errOutL]
    | keyExists k => simp [outOf, errOutL]
    | invalidObj k m => simp [outOf, invalidOutL]
    | user e => simp [outOf, rejectedL, errOutL]
    | rvSetOnCreate => exact h.elim
    | tooLarge a b => exact absurd rfl (ht a b)

/-- **The store's model never answers `EOther`** (at any state), but to a `Get` whose minimum
resource version is above the state's (stage 7b: too large). -/
theorem kStep_err (eD eU : GoInterface) (x : Input) (ks : KSt DObj)
    (hk : x.Kind' = W64 0 ∨ x.Kind' = W64 1 ∨ x.Kind' = W64 2 ∨ uint.nat (minOf x) ≤ ks.rv) :
    (kStep eD eU x ks).2.Err' ≠ W64 4 := by
  unfold kStep
  by_cases h0 : x.Kind' = W64 0
  · rw [ite_eq_left h0]
    refine outOf_err _ (create_noOdd _ _ _) fun a b h => ?_
    unfold KSt.create at h
    repeat' split at h
    all_goals cases h
  rw [ite_eq_right h0]
  by_cases h1 : x.Kind' = W64 1
  · rw [ite_eq_left h1]
    refine outOf_err _ (delete_noOdd _ _ _ _ _ _) fun a b h => ?_
    unfold KSt.delete at h
    repeat' split at h
    all_goals cases h
  rw [ite_eq_right h1]
  by_cases h2 : x.Kind' = W64 2
  · rw [ite_eq_left h2]
    refine outOf_err _ (update_noOdd _ _ _ _ _ _) fun a b h => ?_
    unfold KSt.update at h
    repeat' split at h
    all_goals cases h
  rw [ite_eq_right h2]
  have hmin : uint.nat (minOf x) ≤ ks.rv := by
    rcases hk with h | h | h | h
    · exact absurd h h0
    · exact absurd h h1
    · exact absurd h h2
    · exact h
  refine outOf_err _ (get_noOdd _ _ _ _) fun a b h => ?_
  unfold KSt.get at h
  rw [if_neg (by omega)] at h
  repeat' split at h
  all_goals cases h


/-- **`compacted`'s answer on one watch event is `b`** (K10-38; persistent): not an Error event's
(`false`); an object's (`false`: not a `*metav1.Status`); or an Error event's `*metav1.Status`, whose reason
says (`Expired`: `true`). -/
def evCompAt (v : k8s_io.apimachinery.pkg.watch.Event) (b : Bool) : IProp GF :=
  iprop(⌜v.Type' ≠ k8s_correctness.evError ∧ b = false⌝ ∨
    (∃ o, k8s_correctness.deepRO v.Object' (.obj o) ∗ ⌜b = false⌝) ∨
    ∃ (p : Loc) (st : k8s_io.apimachinery.pkg.apis.«meta».v1.Status),
      ⌜v.Type' = k8s_correctness.evError ∧
        v.Object' = interface.mkOk (go.GoType.PointerType k8s_io.apimachinery.pkg.apis.«meta».v1.Status.ty) #p ∧
        b = decide (st.Reason' = go!"Expired")⌝ ∗ p ↦□ st)

instance evCompAt_persistent (v : k8s_io.apimachinery.pkg.watch.Event) (b : Bool) :
    Persistent (evCompAt (GF := GF) v b) := by
  unfold evCompAt; infer_instance

/-- **`compacted`'s answer on a watch's events `sl` is `b`** (K10-38; persistent): `true` iff one event's is. -/
def evsComp (sl : GoSlice) (b : Bool) : IProp GF :=
  iprop(∃ (vs : List k8s_io.apimachinery.pkg.watch.Event) (bs : List Bool), sl ↦*□ vs ∗
    ([∗list] v;c ∈ vs;bs, evCompAt v c) ∗ ⌜b = bs.any id⌝)

instance evsComp_persistent (sl : GoSlice) (b : Bool) : Persistent (evsComp (GF := GF) sl b) := by
  unfold evsComp; infer_instance

theorem evRep_comp (v : k8s_io.apimachinery.pkg.watch.Event) (r : k8s_correctness.REv) :
    k8s_correctness.evRep (GF := GF) v r ⊢ ∃ b, evCompAt v b := by
  iintro #H
  iunfold k8s_correctness.evRep at H
  icases H with ⟨%hty, #Ho⟩
  by_cases he : v.Type' = k8s_correctness.evError
  · rcases r with ⟨ty, o | s | _⟩
    · iexists false; iunfold evCompAt; iright; ileft; iexists o; iunfold k8s_correctness.evObjRep at Ho
      iframe Ho; ipureintro; rfl
    · iunfold k8s_correctness.evObjRep at Ho
      icases Ho with ⟨%p, %st, %hp, #Hp⟩
      iexists (decide (st.Reason' = go!"Expired")); iunfold evCompAt; iright; iright
      iexists p, st; iframe Hp; ipureintro; exact ⟨he, hp.1, rfl⟩
    · iunfold k8s_correctness.evObjRep at Ho; icases Ho with ⟨⟩
  · iexists false; iunfold evCompAt; ileft; ipureintro; exact ⟨he, rfl⟩

theorem evsRO_comp (sl : GoSlice) (rs : List k8s_correctness.REv) :
    k8s_correctness.evsRO (GF := GF) sl rs ⊢ ∃ b, evsComp sl b := by
  iintro #H
  iunfold k8s_correctness.evsRO at H
  icases H with ⟨%vs, #Hsl, #Hl⟩
  have key : ∀ (vs : List k8s_io.apimachinery.pkg.watch.Event) (rs : List k8s_correctness.REv),
      ([∗list] v;r ∈ vs;rs, k8s_correctness.evRep (GF := GF) v r) ⊢
        ∃ bs : List Bool, [∗list] v;c ∈ vs;bs, evCompAt v c := by
    intro vs
    induction vs with
    | nil => intro rs; iintro -; iexists []; iapply BigSepL2.bigSepL2_nil.2; itrivial
    | cons v vs ih =>
      intro rs
      cases rs with
      | nil =>
        iintro H
        ihave %h := BigSepL2.bigSepL2_length $$ H
        simp at h
      | cons r rs =>
        iintro H
        icases H with ⟨Hv, Ht⟩
        ihave ⟨%b, Hb⟩ := evRep_comp v r $$ Hv
        ihave ⟨%bs, Hbs⟩ := ih rs $$ Ht
        iexists (b :: bs)
        iframe Hb Hbs
  ihave ⟨%bs, #Hbs⟩ := key vs rs $$ Hl
  iexists (bs.any id)
  iunfold evsComp
  iexists vs, bs
  iframe Hsl Hbs
  ipureintro; rfl

/-- An error whose dynamic type is `*storage.StorageError` holds a pointer (K10-40): `compacted`'s type switch
compares the asserted value with `nil`. `errCompOk`'s `.plain` view does not say it (its wrapper disjunct admits a
`*StorageError` with any value); `errIs` does (`storageErrIs`), and `ErrOther` excludes the type. -/
def errPtrVal (err : GoInterface) : Prop :=
  ∀ ii : GoInterfaceOk, err = .ok ii → ii.ty = seTy → ∃ l : Loc, ii.v = #l

/-- **`compacted`'s answer on a store's `Raw` is `b`** (K10-39; persistent): no error and the events' answer
(`evsComp`, a watch's), or the error's answer (`errCompOk`, with `errPtrVal`) and no events (a unary call's).
`compacted` returns before the events on an error, so the halves agree with it apart. -/
def rawComp (r : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Raw) (b : Bool) : IProp GF :=
  iprop((⌜r.Err' = GoInterface.nil⌝ ∗ evsComp r.Events' b) ∨
    (errCompOk r.Err' b ∗ ⌜errPtrVal r.Err' ∧ r.Events' = slice.nil⌝))

instance rawComp_persistent (r : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Raw) (b : Bool) :
    Persistent (rawComp (GF := GF) r b) := by
  unfold rawComp; infer_instance

/-- **`compacted`'s answer on a call's `Raw`, with its provenance** (K10-39; persistent): `compacted` answers `b`
(`rawComp`), and `b` is `true` only on a read at an explicit old revision (`pastReadPubL`) or a pinned one
(`pinnedReadL`). -/
def rawCompOk (x : Input) (r : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Raw) (b : Bool) : IProp GF :=
  iprop(⌜b = true → pastReadPubL x = true ∨ pinnedReadL x = true⌝ ∗ rawComp r b)

instance rawCompOk_persistent (x : Input) (r : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Raw) (b : Bool) :
    Persistent (rawCompOk (GF := GF) x r b) := by
  unfold rawCompOk; infer_instance

theorem errPtrVal_nil : errPtrVal GoInterface.nil := by
  intro ii h; cases h

theorem errPtrVal_mkOk (t : go.GoType) (l : Loc) : errPtrVal (interface.mkOk t #l) := by
  intro ii h _
  simp only [interface.mkOk, GoInterface.ok.injEq] at h; subst h; exact ⟨l, rfl⟩

/-- **An error `errOut` places holds a pointer if it is a `*StorageError`** (K10-41): the store's `*StorageError`s
(`storageErrIs`, `invalidErrMsg`) are pointers, a too-large error and the sentinels are pointers, and `EOther`'s
type is not `*StorageError`. -/
theorem errIs_ptrVal (err : GoInterface) (y : Output) :
    (github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.drvInit : IProp GF) ∗ errIs err y ⊢ ⌜errPtrVal err⌝ := by
  iintro ⟨#Hi, #He⟩
  ihave ⟨%lD, %lU, #HD, #HU, -, -⟩ := drvInit_sents $$ Hi
  iunfold errIs at He
  icases He with (⟨%k, %rv, #Hse, -⟩ | ⟨%k, %rv, #Hse, -⟩ | ⟨%k, %m, #Hse, -⟩ | ⟨#Ht, -⟩ |
    ⟨(#HD' | #HU'), -⟩ | ⟨-, -, %eD, %eU, -, -, %ho⟩)
  · iunfold storageErrIs at Hse
    icases Hse with ⟨%p, %hp, -⟩
    ipureintro; intro ii h _; subst hp
    simp only [interface.mkOk, GoInterface.ok.injEq] at h; subst h; exact ⟨p, rfl⟩
  · iunfold storageErrIs at Hse
    icases Hse with ⟨%p, %hp, -⟩
    ipureintro; intro ii h _; subst hp
    simp only [interface.mkOk, GoInterface.ok.injEq] at h; subst h; exact ⟨p, rfl⟩
  · iunfold invalidErrMsg at Hse
    icases Hse with ⟨%l, %xl, %hl, -, -⟩
    ipureintro; intro ii h _; subst hl
    simp only [interface.mkOk, GoInterface.ok.injEq] at h; subst h; exact ⟨l, rfl⟩
  · ihave %hp := apierrors.tooLargeErrIs_ptr err $$ Ht
    obtain ⟨l, rfl⟩ := hp
    ipureintro; intro ii h _
    simp only [interface.mkOk, GoInterface.ok.injEq] at h; subst h; exact ⟨l, rfl⟩
  · icombine HD HD' gives %Heq
    subst Heq
    ipureintro; intro ii h _
    simp only [sentV, interface.mkOk, GoInterface.ok.injEq] at h; subst h; exact ⟨lD, rfl⟩
  · icombine HU HU' gives %Heq
    subst Heq
    ipureintro; intro ii h _
    simp only [sentV, interface.mkOk, GoInterface.ok.injEq] at h; subst h; exact ⟨lU, rfl⟩
  · ipureintro; intro ii h ht
    obtain ⟨_, _, ii', h', hne, _⟩ := ho
    rw [h] at h'; cases h'; exact absurd ht hne

/-- **A unary call's `rawCompOk`** (K10-41): `callD.spec`'s `callCompP` and its error's `errPtrVal` and `nil`
events give `rawComp`'s error half. -/
theorem rawCompOk_of_callCompP (x : Input) (y : Output)
    (h : errPtrVal y.Raw'.Err' ∧ y.Raw'.Events' = slice.nil) :
    callCompP (GF := GF) x y ⊢ ∃ b, rawCompOk x y.Raw' b := by
  iunfold callCompP
  iintro ⟨%b, #He, %hp⟩
  iexists b
  iunfold rawCompOk
  isplitr
  · ipureintro; exact hp
  iunfold rawComp
  iright
  iframe He
  ipureintro; exact h

/-- **A watch's `rawCompOk`** (K10-41): `runWatchD.spec`'s `nil` error and `evsComp`; a watch is a pinned read. -/
theorem rawCompOk_watch (x : Input) (r : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Raw)
    (hk : x.Kind' = W64 5) (he : r.Err' = GoInterface.nil) :
    (∃ b, evsComp (GF := GF) r.Events' b) ⊢ ∃ b, rawCompOk x r b := by
  iintro ⟨%b, Hb⟩
  iexists b
  iunfold rawCompOk
  isplitr
  · ipureintro; intro _; right; simp [pinnedReadL, hk]
  iunfold rawComp
  ileft
  iframe Hb
  ipureintro; exact he
end defs

end k8s_etcd3
end EtcdGrove
end Perennial

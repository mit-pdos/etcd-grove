/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty).

**The traced stable store meets raft's store contract with the image hooks' tokens** (`iface/StoresH.lean`'s
`isStableStoreH`), over the kit's store (`isStableStore`): `tst_isStableStoreH`, from the specs of its
methods (hypotheses, which the linking module passes) and the caller's laws held by `isTStable` (`syncLaw`,
`stWriteLaw`: the report of each write, which arms it).

**The traced log store meets `isLogStoreH`** (helper ls, 2026-11-30): `tl_isLogStoreH`, the same way, with the
caller's `logWriteLaw`/`logDelLaw`; raft's `DeleteRange` clause lends the reader's token and a peek at the store
(`logPeek`) for the wrapper's `FirstIndex`/`LastIndex` reads, and raft never stores an empty batch. The wrapper
hides a `CommitTrackingLogStore` (it is a `raft.LogStore` and nothing more).
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedStable__Get
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedStable__GetUint64
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedStable__Set
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedStable__SetUint64
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedLogs__FirstIndex
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedLogs__LastIndex
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedLogs__GetLog
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedLogs__StoreLogs
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedLogs__StoreLog
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedLogs__DeleteRange

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (StableOp StableAbs isStableStoreH LogOp LogAbs isLogStoreH)

section results
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

/-- **The traced stable store `s` is a stable store with the image hooks' tokens** `Ar`/`Cl`. -/
theorem tst_isStableStoreH
    (wp_GetUint64 : tracedStable.GetUint64.spec (GF := GF))
    (wp_SetUint64 : tracedStable.SetUint64.spec (GF := GF))
    (wp_Get : tracedStable.Get.spec (GF := GF))
    (wp_Set : tracedStable.Set.spec (GF := GF))
    (s : Loc) (tc : TracerCtx GF) (x : GoInterfaceOk) (own : StableAbs → IProp GF)
    (Ws Wb Ar Cl : StableOp → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗
      isTStable s tc x own Ws Wb Ar Cl ⊢
      isStableStoreH (interface.mk (go.GoType.PointerType tracedStable.ty) #s) own Ws Wb Ar Cl := by
  iintro ⟨#Hpkg, #Hts⟩
  unfold isStableStoreH
  isplitr
  · iintro !> %key %kb %tid %Φ Hk Htok HAU
    iapply (wp_GetUint64 s tc x own Ws Wb Ar Cl key kb tid) $$ %Φ [Hk Htok] HAU
    iframe Hpkg Hts Hk Htok
  isplitr
  · iintro !> %key %kb %v %Φ Hk HW HAU
    iapply (wp_SetUint64 s tc x own Ws Wb Ar Cl key kb v) $$ %Φ [Hk HW] HAU
    iframe Hpkg Hts Hk HW
  isplitr
  · iintro !> %key %kb %tid %Φ Hk Htok HAU
    iapply (wp_Get s tc x own Ws Wb Ar Cl key kb tid) $$ %Φ [Hk Htok] HAU
    iframe Hpkg Hts Hk Htok
  · iintro !> %key %vs %kb %vb %Φ Hk Hv HW HAU
    iapply (wp_Set s tc x own Ws Wb Ar Cl key vs kb vb) $$ %Φ [Hk Hv HW] HAU
    iframe Hpkg Hts Hk Hv HW

/-- **The traced log store `s` is a log store with the image hooks' tokens** `Ar`/`Cl` (no commit tracking). -/
theorem tl_isLogStoreH
    (wp_LastIndex : tracedLogs.LastIndex.spec (GF := GF))
    (wp_FirstIndex : tracedLogs.FirstIndex.spec (GF := GF))
    (wp_GetLog : tracedLogs.GetLog.spec (GF := GF))
    (wp_StoreLogs : tracedLogs.StoreLogs.spec (GF := GF))
    (wp_StoreLog : tracedLogs.StoreLog.spec (GF := GF))
    (wp_DeleteRange : tracedLogs.DeleteRange.spec (GF := GF))
    (s : Loc) (tc : TracerCtx GF) (x : GoInterfaceOk) (own : LogAbs → IProp GF)
    (Wl Ar Cl : LogOp → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗
      isTLogs s tc x own Wl Ar Cl ⊢
      isLogStoreH (interface.mk (go.GoType.PointerType tracedLogs.ty) #s) own Wl Ar Cl := by
  iintro ⟨#Hpkg, #Hts⟩
  unfold isLogStoreH
  isplitr
  · iintro !> %tid %Φ Htok HAU
    iapply (wp_LastIndex s tc x own Wl Ar Cl tid) $$ %Φ [Htok] HAU
    iframe Hpkg Hts Htok
  isplitr
  · iintro !> %tid %Φ Htok HK
    iapply (wp_FirstIndex s tc x own Wl Ar Cl tid) $$ %Φ [Htok] HK
    iframe Hpkg Hts Htok
  isplitr
  · iintro !> %idx %ptr %lv0 %tid %Φ Hp Htok HAU
    iapply (wp_GetLog s tc x own Wl Ar Cl idx ptr lv0 tid) $$ %Φ [Hp Htok] HAU
    iframe Hpkg Hts Hp Htok
  isplitr
  · iintro !> %sl %dq %ptrs %first %es %Φ %h Hsl Hps HW HAU
    iapply (wp_StoreLogs s tc x own Wl Ar Cl sl dq ptrs first es) $$ %Φ [Hsl Hps HW] HAU
    iframe Hpkg Hts Hsl Hps HW
    ipureintro; exact h
  isplitr
  · iintro !> %p %first %e %Φ %h Hp HW HAU
    iapply (wp_StoreLog s tc x own Wl Ar Cl p first e) $$ %Φ [Hp HW] HAU
    iframe Hpkg Hts Hp HW
    ipureintro; exact h
  isplitr
  · iintro !> %main %mn %mx %tid %Φ %h Htok #Hpk HW HAU
    iapply (wp_DeleteRange s tc x own Wl Ar Cl main mn mx tid) $$ %Φ [Htok HW] HAU
    iframe Hpkg Hts Htok Hpk HW
    ipureintro; exact h
  ileft
  ipureintro
  go_type_set

end results

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial

/-
**The txn range reads at a context of the txn package** (`mvcc.txnCtx`: an `isContext`, or one whose
`Done()` is `nil`): `txn.executeRange`, `txn.Range` and `txn.Count`'s statements before #101 item 7
(ledger "stream context (7)"), corollaries of their specs at `κ = mvcc.ctxK` (`mvcc.reqCtx_of_txnCtx`,
`mvcc.reqCtx_never`). The unary callers (`EtcdServer.Range`, `applierV3backend.Range`, `executeTxn`) use these.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.executeRange
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.Range
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.Count

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.txn
  go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.storage.mvcc
open mvcc.api (MvccState MTxn MvccName)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions]

local notation "pkgInit" => isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn

/-- **`txn.executeRange.spec` at a `txnCtx`** (never done if `nd`): a context error is `isCtxErr`'s. -/
abbrev txn.executeRange.specCtx : Prop :=
  ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (nd : Bool) (lg : Loc)
    (tw : GoInterface) (γ : MvccName) (trace : Loc) (te : Bool) (k : MTxn) (r : Loc) (dq : DFrac) (o : OpFull)
    (withTotal : Bool),
  {{ pkgInit ∗ mvcc.api.mvccTxn tw γ trace k ∗ traceutil.ownTrace trace te ∗ mvcc.txnCtx ctx cd ∗
      (if nd then mvcc.neverDone cd else iprop(True)) ∗ traceutil.ctxTraceIs ctx (some trace) ∗
      txn.rangeRequestAt r dq o ∗
      ⌜txn.Reach k.state ∧ txn.validSortTarget o⌝ }}
    (App (App (App (App (App (Val (@! txn.executeRange)) (Val #(GoInterface.ok ctx))) (Val #lg))
      (Val #tw)) (Val #r)) (Val #withTotal))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      mvcc.api.mvccTxn tw γ trace k ∗ traceutil.ownTrace trace te ∗ txn.rangeRequestAt r dq o ∗
      txn.rangeResult resp err k.readLog k.readRev k.state.crev o withTotal ∗ txn.rangeHdr resp err ∗
      txn.rangeRtIf resp err ∗
      ⌜nd = true → err = GoInterface.nil ∨ sint.Z k.readRev < sint.Z o.base.rev ∨
        sint.Z (mvcc.rangeRev k.readRev o.base.rev) < k.state.crev⌝ }}

theorem txn.executeRange.spec_ctx (h : txn.executeRange.spec (GF := GF) (hG := hG)) :
    txn.executeRange.specCtx (GF := GF) (hG := hG) := by
  intro ctx cd nd lg tw γ trace te k r dq o withTotal
  iintro %Φ ⟨#Hpkg, Htx, Htr, #Hctx, #Hnd, #Hct, Hr, Hpre⟩ HΦ
  ihave #Hrq := mvcc.reqCtx_of_txnCtx ctx cd $$ Hctx
  ihave #Hrq' := mvcc.reqCtx_never mvcc.ctxK nd ctx cd $$ Hrq Hnd
  iapply (h mvcc.ctxK ctx cd nd lg tw γ trace te k r dq o withTotal) $$ %Φ [Htx Htr Hr Hpre]
  · simp only [mvcc.ctxK_tok]
    iframe Htx Htr Hr Hpre
    iframe #
  inext
  simp only [mvcc.ctxK_tok, mvcc.ctxK_errIs]
  iintro %resp %err ⟨Htx, Htr, -, Hrest⟩
  iapply HΦ
  iframe Htx Htr Hrest

/-- **`txn.Range.spec` at a `txnCtx`** (never done if `nd`): a context error is `isCtxErr`'s. -/
abbrev txn.Range.specCtx : Prop :=
  ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (nd : Bool) (lg : Loc)
    (kv : GoInterface) (γ : MvccName) (r : Loc) (dq : DFrac) (o : OpFull) (withTotal : Bool) (ot : Option Loc)
    (te : Bool) (Q : MvccState → IProp GF),
  {{ pkgInit ∗ mvcc.api.isMvcc kv γ ∗ mvcc.api.mvccReaders γ 1 ∗
      txn.rangeRequestAt r dq o ∗ mvcc.txnCtx ctx cd ∗
      traceutil.ctxTraceIs ctx ot ∗ traceutil.ownTraceOpt ot te ∗
      (if nd then mvcc.neverDone cd else iprop(True)) ∗ zapLoggerOrNil lg ∗ ⌜txn.validSortTarget o⌝ ∗
      txn.readAU γ Q }}
    (App (App (App (App (App (Val (@! txn.Range)) (Val #(GoInterface.ok ctx))) (Val #lg)) (Val #kv))
      (Val #r)) (Val #withTotal))
  {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
      mvcc.api.mvccReaders γ 1 ∗ txn.rangeRequestAt r dq o ∗
      ⌜trace ≠ null⌝ ∗ traceutil.ownTrace trace false ∗
      ⌜∀ t0, ot = some t0 → te = false → trace = t0⌝ ∗
      ∃ σ : MvccState, Q σ ∗ ⌜txn.Reach σ⌝ ∗
        txn.rangeResult resp err σ.log (W64 (σ.rev : Int)) σ.crev o withTotal ∗
        txn.rangeHdr resp err ∗ txn.rangeRtIf resp err ∗
        ⌜nd = true → err = GoInterface.nil ∨ sint.Z (W64 (σ.rev : Int)) < sint.Z o.base.rev ∨
          sint.Z (mvcc.rangeRev (W64 (σ.rev : Int)) o.base.rev) < σ.crev⌝ }}

theorem txn.Range.spec_ctx (h : txn.Range.spec (GF := GF) (hG := hG)) :
    txn.Range.specCtx (GF := GF) (hG := hG) := by
  intro ctx cd nd lg kv γ r dq o withTotal ot te Q
  iintro %Φ ⟨#Hpkg, Hkv, Hrd, Hr, #Hctx, Hct, Hto, #Hnd, Hlg, Hvst, Hau⟩ HΦ
  ihave #Hrq := mvcc.reqCtx_of_txnCtx ctx cd $$ Hctx
  ihave #Hrq' := mvcc.reqCtx_never mvcc.ctxK nd ctx cd $$ Hrq Hnd
  iapply (h mvcc.ctxK ctx cd nd lg kv γ r dq o withTotal ot te Q) $$ %Φ [Hkv Hrd Hr Hct Hto Hlg Hvst Hau]
  · simp only [mvcc.ctxK_tok]
    iframe Hkv Hrd Hr Hct Hto Hlg Hvst Hau
    iframe #
  inext
  simp only [mvcc.ctxK_tok, mvcc.ctxK_errIs]
  iintro %resp %trace %err ⟨Hrd, -, Hrest⟩
  iapply HΦ
  iframe Hrd Hrest

/-- **`txn.Count.spec` at a `txnCtx`**. -/
abbrev txn.Count.specCtx : Prop :=
  ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (lg : Loc) (kv : GoInterface)
    (γ : MvccName) (key rangeEnd : GoSlice) (k e : GoString) (revision : w64) (ot : Option Loc)
    (te : Bool) (Q : MvccState → IProp GF),
  {{ pkgInit ∗ mvcc.api.isMvcc kv γ ∗ mvcc.api.mvccReaders γ 1 ∗
      key ↦*□ k ∗ rangeEnd ↦*□ e ∗
      mvcc.txnCtx ctx cd ∗ traceutil.ctxTraceIs ctx ot ∗ traceutil.ownTraceOpt ot te ∗
      zapLoggerOrNil lg ∗ ⌜sint.Z key.len < 2 ^ 63 - 1⌝ ∗ ⌜rangeEnd = slice.nil ∨ e ≠ []⌝ ∗
      txn.readAU γ Q }}
    (App (App (App (App (App (App (Val (@! txn.Count)) (Val #(GoInterface.ok ctx))) (Val #lg))
      (Val #kv)) (Val #key)) (Val #rangeEnd)) (Val #revision))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      mvcc.api.mvccReaders γ 1 ∗
      (∃ tr : Loc, traceutil.ownTrace tr false ∗ ⌜∀ t0, ot = some t0 → te = false → tr = t0⌝) ∗
      ∃ σ : MvccState, Q σ ∗ ⌜txn.Reach σ⌝ ∗
        ((⌜err = GoInterface.nil ∧ sint.Z revision ≤ (σ.rev : Int) ∧
            n = W64 ((rangeIn (mvcc.stateAt σ.log (sint.nat (mvcc.rangeRev (W64 (σ.rev : Int)) revision)))
              (txn.countOp k (txn.rangeEndOf rangeEnd e) revision)).length : Int)⌝) ∨
         (⌜(σ.rev : Int) < sint.Z revision ∧ n = W64 0⌝ ∗ ∃ ef : GoInterfaceOk,
            globalAddr ErrFutureRev ↦□ GoInterface.ok ef ∗ ⌜err = GoInterface.ok ef⌝) ∨
         (⌜sint.Z revision ≤ (σ.rev : Int) ∧
            sint.Z (mvcc.rangeRev (W64 (σ.rev : Int)) revision) < σ.crev ∧ n = W64 0⌝ ∗
            ∃ ec : GoInterfaceOk,
            globalAddr ErrCompacted ↦□ GoInterface.ok ec ∗ ⌜err = GoInterface.ok ec⌝)) }}

theorem txn.Count.spec_ctx (h : txn.Count.spec (GF := GF) (hG := hG)) :
    txn.Count.specCtx (GF := GF) (hG := hG) := by
  intro ctx cd lg kv γ key rangeEnd k e revision ot te Q
  iintro %Φ ⟨#Hpkg, Hkv, Hrd, Hk, He, #Hctx, Hct, Hto, Hlg, Hklen, Hend, Hau⟩ HΦ
  ihave #Hrq := mvcc.reqCtx_of_txnCtx ctx cd $$ Hctx
  iapply (h mvcc.ctxK ctx cd lg kv γ key rangeEnd k e revision ot te Q) $$ %Φ
    [Hkv Hrd Hk He Hct Hto Hlg Hklen Hend Hau]
  · simp only [mvcc.ctxK_tok]
    iframe Hkv Hrd Hk He Hct Hto Hlg Hklen Hend Hau
    iframe #
  inext
  simp only [mvcc.ctxK_tok]
  iintro %n %err ⟨Hrd, -, Hrest⟩
  iapply HΦ
  iframe Hrd Hrest

end defs

end EtcdGrove
end Perennial

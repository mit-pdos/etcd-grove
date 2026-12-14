/- I-L, I-B. Pass the inner store's timer handoff through the watch lock. -/
module
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.RestoreTimerDefs
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore__Restore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]


open mvcc.api

abbrev mvcc.watchableStore.Restore.specWith (V Rpost : IProp GF) (q : Qp)
    (Z : mvcc.PhysNames → IProp GF)
    (s st : Loc) (γ : mvcc.WsNames) (b' : GoInterface) (d' : mvcc.KBReal) (γb' : GName)
    (P' : IProp GF) (R : mvcc.Log) (c : Int) (r : mvcc.CmpRecs) (Ls : List w64) (Rr : IProp GF)
    (hkH : Option val) (dqh : DFrac) (PreH QH PostH XH YH : IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.restoreRcptM d' ([[], []] ++ R) ∗ mvcc.crevPermAt γ.st r.finRev ∗
      mvcc.crevPermAt γ.st r.crev ∗
      mvcc.isWatchableStore s st γ ∗ ⌜∃ d, γ.st.kb = some d ∧ d'.cm = d.cm⌝ ∗
      mvcc.restoreRightM st γ.st c ∗ mvcc.writerFrag γ.st ∗ mvcc.writerOwn γ.st ∗
      mvcc.certOk γ.st ([[], []] ++ R) ∗
      (∀ p : mvcc.PhysNames, ⌜p.bucket = γb' ∧ p.kb = some d'⌝ →
        mvcc.restoreFixM d' (γ.st.withPhys p) -∗ mvcc.storeBackendTR b' st (γ.st.withPhys p) P' r) ∗
      (∀ p : mvcc.PhysNames, ⌜p.bucket = γb' ∧ p.kb = some d'⌝ →
        mvcc.keyCleanReadR b' (mvcc.bucketViewC (γ.st.withPhys p))
          iprop(mvcc.storeRT (γ.st.withPhys p) ∗ mvcc.restoreRegM d')
          (mvcc.kbRecs (γ.st.withPhys p).kb (γ.st.withPhys p).bucket r) r) ∗
      V ∗ mvcc.kbNoDelOff (some d') ∗
      mvcc.kbRegRight (some d') ∗
      mvcc.restoreRegM d' ∗ mvcc.kbSRM (some d') ∗ mvcc.kbWTSupplyM (some d') ∗ mvcc.resumeCtxM d' r P' hkH PreH QH PostH dqh XH YH ∗
      mvcc.restoreReads d' ∗
      lease.leaseOwn γ.st.leases Ls ∅ ∗
      ⌜∀ it lid, (mvcc.pendItems ([[], []] ++ R) []).lookup it = some lid →
        lid ∈ Ls ∧ (it.Key'.length : Int) < 2 ^ 63 - 1⌝ ∗
      mvcc.api.shareTok γ.st.api 1 ∗ mvcc.restoreCb γ.st ([[], []] ++ R) r.crev Rr }}
    (App (Val (s @!! go.GoType.PointerType watchableStore.ty @!! go!"Restore")) (Val #b'))
  {{ RET #GoInterface.nil; ∃ p' : mvcc.PhysNames,
      ⌜p'.bucket = γb' ∧ p'.kb = some d'⌝ ∗
      mvcc.storeCloserM st (γ.st.withPhys p') r.crev ∗
      Z p' ∗ mvcc.writerOwn (γ.st.withPhys p') ∗
      mvcc.hookP (γ.st.withPhys p') P' ∗ mvcc.writerReg st (γ.st.withPhys p') ∗
      mvcc.resumeBackM d' r hkH dqh PostH YH ∗
      mvcc.compactJobResM γ.st.kb ∗
      mvcc.restoreOpenStock γ.st (mvcc.nReaders - 1 - mvcc.nJobRd γ.st.kb) ∗
      mvcc.storeRT (γ.st.withPhys p') ∗
      lease.leaseOwn γ.st.leases Ls (mvcc.pendItems ([[], []] ++ R) []) ∗
      mvcc.api.shareTok γ.st.api q ∗ Rpost }}

abbrev mvcc.watchableStore.Restore.specT : Prop :=
  ∀ (s st : Loc) (γ : mvcc.WsNames) (b' : GoInterface) (d' : mvcc.KBReal) (γb' : GName)
    (P' : IProp GF) (R : mvcc.Log) (c : Int) (r : mvcc.CmpRecs) (Ls : List w64) (Rr : IProp GF)
    (hkH : Option val) (dqh : DFrac) (PreH QH PostH XH YH : IProp GF)
    (D : backend.Data) (M : CoPset) (Z : GName → IProp GF),
    mvcc.restoreLogOk R → mvcc.kbCmpM γ.st.kb → d'.cm = true → ↑mvcc.writerN ⊆ M →
    mvcc.watchableStore.Restore.specWith (GF := GF) (hG := hG)
      (mvcc.restoreImageSplitM d' γb' ([[], []] ++ R) r D)
      Rr TimerSlot.callerShare (restoreTimerClient γ.st d' Z)
      s st γ b' d' γb' P' R c r Ls iprop(Rr ∗ restoreTimerHandoff (mvccNameOf γ.st) d' D M Z)
      hkH dqh PreH QH PostH XH YH

end defs
end EtcdGrove
end Perennial

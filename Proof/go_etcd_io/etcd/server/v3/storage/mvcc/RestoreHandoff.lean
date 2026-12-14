/- I-L, I-B. Split the image before the clean read and join it when
registering the restored writer. The caller chooses the mask and the
fraction of the backend that remains available to resumed compaction. -/
module
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.RestoreTimerViews
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__Restore
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__compactLockfree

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


def mvcc.restoreImagePart (d : mvcc.KBReal) (γb : GName) (L : mvcc.Log) (r : mvcc.CmpRecs)
    (I : IProp GF) : IProp GF :=
  iprop(∃ ents : List mvcc.KvEnt,
    mvcc.kbViewC (some d) γb (1 : Qp).half (mvcc.bucketOfEnts ents) ∗
    (I -∗ mvcc.kbViewC (some d) γb (1 : Qp).half (mvcc.bucketOfEnts ents) ∗
      mvcc.kbVals (some d) (mvcc.recBytes r.fin, mvcc.recBytes r.sched) ∅) ∗
    mvcc.kbRecs (some d) γb r ∗ ⌜mvcc.recsOk L r ∧ mvcc.recsPos r ∧ mvcc.entsCutAt L r.crev ents⌝)

/-- At the last restore round, trade the callback result for the remaining
image evidence. Return the writer resources to the caller in the same update. -/
def mvcc.restoreExchange (s : Loc) (γ : mvcc.StoreNames) (d : mvcc.KBReal) (M : CoPset)
    (I Rr Rpost : IProp GF) (q : Qp) (Z : mvcc.PhysNames → IProp GF) : Prop :=
  Rr ={⊤, M}=∗ I ∗ (∀ p : mvcc.PhysNames, ⌜p.kb = some d⌝ -∗
    mvcc.writerInv s γ ∗ mvcc.writerReg s (γ.withPhys p) ∗
    mvcc.slotFr γ ∗ mvcc.writerFrag (γ.withPhys p) ={M, ⊤}=∗
    (Z p ∗ Rpost) ∗ mvcc.api.shareTok γ.api q)

/-- The store at the new names once `restore()` is done, before its resumed compaction: `s.mu`'s
resource with the lag, the new compaction right, and what the switch left. -/
def mvcc.restoreReadyWith (J : IProp GF) (q : Qp)
    (s : Loc) (γ : mvcc.StoreNames) (p' : mvcc.PhysNames) (o' : mvcc.StoreObjs)
    (R : mvcc.Log) (r : mvcc.CmpRecs) : IProp GF :=
  iprop(mvcc.muInvLag s (γ.withPhys p') r.crev r.finRev ∗ mvcc.compactRightR s (γ.withPhys p') r.crev ∗
    mvcc.storeRT (γ.withPhys p') ∗ J ∗ ghostVar γ.wr 1 () ∗
    mvcc.fieldShareAt s (γ.withPhys p') (1 : Qp).half o' ∗
    mvcc.fieldShareAt s (γ.withPhys p') (1 : Qp).half.half o' ∗
    mvcc.retiredAt γ 3 ∗ ghostVar γ.wsd (1 : Qp).half () ∗
    mvcc.restoreOnRest γ R ∗
    (if r.finRev = r.crev then ghostVar γ.wsd (1 : Qp).half.half () else iprop(True)) ∗
    mvcc.idxCert γ.idx ([[], []] ++ R) ∗ mvcc.api.shareTok γ.api q ∗ □ mvcc.writerReg s (γ.withPhys p'))

/-- `restore()`'s end (after its resumed compaction, if any). -/
def mvcc.restoreFinWith (J : IProp GF) (q : Qp)
    (s : Loc) (γ : mvcc.StoreNames) (p' : mvcc.PhysNames) (o' : mvcc.StoreObjs)
    (d' : mvcc.KBReal) (R : mvcc.Log) (r : mvcc.CmpRecs) (hkH : Option val) (dqh : DFrac)
    (PostH YH : IProp GF) : IProp GF :=
  iprop(|={⊤}=> (mvcc.muInvAt s (γ.withPhys p') 1 r.crev ∗ ghostVar γ.wr 1 () ∗
    mvcc.fieldShareAt s (γ.withPhys p') (1 : Qp).half o' ∗ mvcc.compactRightR s (γ.withPhys p') r.crev ∗
    mvcc.fieldShareAt s (γ.withPhys p') (1 : Qp).half.half o' ∗
    mvcc.storeRT (γ.withPhys p') ∗ J ∗ mvcc.resumeBackM d' r hkH dqh PostH YH ∗
    ghostVar γ.wsd (1 : Qp).half.half () ∗ mvcc.retiredAt γ 3 ∗ ghostVar γ.wsd (1 : Qp).half () ∗
    mvcc.restoreOnRest γ R ∗
    mvcc.idxCert γ.idx ([[], []] ++ R) ∗ mvcc.api.shareTok γ.api q ∗ □ mvcc.writerReg s (γ.withPhys p')))

abbrev mvcc.store.compactLockfree.specAt (q : Qp) : Prop :=
  ∀ (s : Loc) (γ : mvcc.StoreNames) (rev : w64) (cp : Int) (P : IProp GF) (hk : Option val)
    (Pre Q Post : IProp GF) (dq : DFrac) (X Y : IProp GF),
  mvcc.storeCmp γ → cp < sint.Z rev → 1 ≤ sint.Z rev →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isStore s γ ∗ mvcc.muInvLag s γ (sint.Z rev) cp ∗ mvcc.compactRightR s γ (sint.Z rev) ∗
      mvcc.crevPermAt γ (sint.Z rev) ∗
      mvcc.lockCtxM γ P hk Pre Q Post dq ∗ mvcc.storeRT γ ∗ mvcc.kbWTSupplyM γ.kb ∗ ghostVar γ.wr 1 () ∗
      mvcc.api.shareTok γ.api q ∗ X ∗ mvcc.storeReq γ X (fun _ => Y) }}
    (App (Val (s @!! go.GoType.PointerType store.ty @!! go!"compactLockfree")) (Val #rev))
  {{ (ch : GoChan) (err : GoInterface), RET (PairV #ch #err); mvcc.storeRT γ ∗ mvcc.lockBackM γ P hk dq ∗
      ghostVar γ.wr 1 () ∗ mvcc.api.shareTok γ.api q ∗ ⌜err = GoInterface.nil⌝ ∗ mvcc.muInvAt s γ 1 (sint.Z rev) ∗
      mvcc.compactRightR s γ (sint.Z rev) ∗ mvcc.crevLb γ.idx (sint.Z rev) ∗ Post ∗
      mvcc.compactChan ch (mvcc.compactDone s γ (sint.Z rev)) ∗ mvcc.lagTok γ (sint.Z rev) cp ∗ Y }}

/-- Both Restore modes use the same reader pools, with a separate
token for the compaction job when it is enabled. -/
abbrev mvcc.restoreOpenStock (γ : mvcc.StoreNames) (n : Nat) : IProp GF :=
  iprop([∗list] _x ∈ List.replicate n (), mvcc.storeOpen γ)

abbrev mvcc.restoreReads (d : mvcc.KBReal) : IProp GF :=
  iprop([∗list] _x ∈ List.replicate mvcc.nReaders (), mvcc.kbRT (some d))

abbrev mvcc.store.Restore.specWith (V Rpost : IProp GF) (q : Qp) (Z : mvcc.PhysNames → IProp GF)
    (s : Loc) (γ : mvcc.StoreNames) (b' : GoInterface) (d' : mvcc.KBReal) (γb' : GName)
    (P' : IProp GF) (L R : mvcc.Log) (c : Int) (r : mvcc.CmpRecs) (Ls : List w64) (Rr : IProp GF)
    (hkH : Option val) (dqh : DFrac) (PreH QH PostH XH YH : IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.restoreRcptM d' ([[], []] ++ R) ∗ mvcc.crevPermAt γ r.finRev ∗ mvcc.crevPermAt γ r.crev ∗
      mvcc.isStore s γ ∗ ⌜∃ d, γ.kb = some d ∧ d'.cm = d.cm⌝ ∗
      mvcc.restoreRightM s γ c ∗ mvcc.fieldShare s γ (1 : Qp).half.half ∗ mvcc.wsDep γ ∗
      mvcc.writerFrag γ ∗ mvcc.writerOwn γ ∗
      mvcc.idxCert γ.idx L ∗
      (if γ.watchQ then mvcc.logQ γ L else iprop(True)) ∗
      mvcc.certOk γ ([[], []] ++ R) ∗
      (∀ p : mvcc.PhysNames, ⌜p.bucket = γb' ∧ p.kb = some d'⌝ →
        mvcc.restoreFixM d' (γ.withPhys p) -∗ mvcc.storeBackendTR b' s (γ.withPhys p) P' r) ∗
      (∀ p : mvcc.PhysNames, ⌜p.bucket = γb' ∧ p.kb = some d'⌝ →
        mvcc.keyCleanReadR b' (mvcc.bucketViewC (γ.withPhys p))
          iprop(mvcc.storeRT (γ.withPhys p) ∗ mvcc.restoreRegM d')
          (mvcc.kbRecs (γ.withPhys p).kb (γ.withPhys p).bucket r) r) ∗
      V ∗ mvcc.kbNoDelOff (some d') ∗
      mvcc.kbRegRight (some d') ∗
      mvcc.restoreRegM d' ∗ mvcc.kbSRM (some d') ∗ mvcc.kbWTSupplyM (some d') ∗ mvcc.resumeCtxM d' r P' hkH PreH QH PostH dqh XH YH ∗
      mvcc.restoreReads d' ∗
      lease.leaseOwn γ.leases Ls ∅ ∗
      ⌜∀ it lid, (mvcc.pendItems ([[], []] ++ R) []).lookup it = some lid →
        lid ∈ Ls ∧ (it.Key'.length : Int) < 2 ^ 63 - 1⌝ ∗
      mvcc.api.shareTok γ.api 1 ∗ mvcc.restoreCb γ ([[], []] ++ R) r.crev Rr }}
    (App (Val (s @!! go.GoType.PointerType store.ty @!! go!"Restore")) (Val #b'))
  {{ RET #GoInterface.nil; ∃ p' : mvcc.PhysNames,
      ⌜p'.bucket = γb' ∧ p'.kb = some d'⌝ ∗
      mvcc.storeCloserM s (γ.withPhys p') r.crev ∗
      mvcc.fieldShare s γ (1 : Qp).half.half ∗ mvcc.wsDep γ ∗
      Z p' ∗ mvcc.writerOwn (γ.withPhys p') ∗
      mvcc.hookP (γ.withPhys p') P' ∗ mvcc.writerReg s (γ.withPhys p') ∗
      mvcc.idxCert γ.idx ([[], []] ++ R) ∗
      (if γ.watchQ then mvcc.logQ γ ([[], []] ++ R) else iprop(True)) ∗
      mvcc.resumeBackM d' r hkH dqh PostH YH ∗
      mvcc.compactJobResM γ.kb ∗
      mvcc.restoreOpenStock γ (mvcc.nReaders - 1 - mvcc.nJobRd γ.kb) ∗
      mvcc.storeRT (γ.withPhys p') ∗
      lease.leaseOwn γ.leases Ls (mvcc.pendItems ([[], []] ++ R) []) ∗
      mvcc.api.shareTok γ.api q ∗ mvcc.api.nlLb γ.api ([[], []] ++ R) ∗ Rpost ∗ ⌜γ.watchQ = true → L <+: [[], []] ++ R⌝ }}

end defs
end EtcdGrove
end Perennial

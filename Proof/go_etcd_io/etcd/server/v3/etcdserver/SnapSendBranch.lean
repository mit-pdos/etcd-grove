/-
**`applyAll`'s `msgSnapC` branch: the sender's backend and store contracts** (D22 S-h, 2026-10-20;
`notes/decisions.md`, "D22 S-h carried out"). Lean-first (no Rocq counterpart).

(2026-10-31, S1) The branch is live again: `msgSnapC` carries raft's `MsgSnap`s (`isRNMsgSnapC`'s
`rnSnapMsg`), which `applyAll` merges with the backend's image when the guard holds
(`notes/decisions.md`, "The merged snapshot's index guard"). This file has what the branch's proof
uses beside `SnapCert.lean`'s `srv_merged_sent`: the bag's nonblocking receive
(`chanBag_nbRecv`), the conf states' agreement (`csPts_agree`), the merged message as the network's
snapshot bundle (`srvMerged_bundle`), the snapshot window (`mergedCreate_window`, the contracts
`createMergedSnapshotMessage` takes of `s.KV().Commit()` and `s.be.Snapshot()`, the snapshot's
image `mergedImg`) and the image (`merged_image`, as the network's image certificate). (2026-10-27
to 2026-10-31 the branch was dead, `rnSnapMsg` `False`; until 2026-10-27 this file proved it from
raft's internals, `snapBranch_send`, deleted with the port onto raft's node API.) The rest are the
sender's contract of `s.KV().Commit()` (`srvKVCommitOk_of_kv`) and the stored-index window
(`commitReq_freeze`, `snapObsA`). (Strict M1, 2026-11-06: over mvcc's API, `KV.Commit.contract` and
`mvccImage_snapshot.law` at the writer's update (`KVStoreLaws.snapImageG`), compacting stores
included; until then over the sole writer, `backend.Snapshot`'s view and SNAPSHOT-SORRY #7-cmp.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.CompactArm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyRDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBuild
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvSnapSend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__createMergedSnapshotMessage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__sendMergedSnap
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Snapshot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStoreLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.HooksBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.BackendHooks__OnPreCommitUnsafe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyKVCore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AppliedOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapCert
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyCmpArm
import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReplayJob

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}
/- (T10 session 10) Generic over the apply protocol's image row `Rw` where the row plays no part. -/
variable {Rw : TRow GF}
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}
-- (keepfix-d) the consistent index's pair predicate (`isCI ci γ CP`)
variable {CP : w64 → w64 → IProp GF}
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

-- (the mvcc merge, 2026-11-06) `lean`'s `backend.Snapshot.spec_of_specF2` and
-- `srvBeSnapOk_of_backend` (F2's route over `backend.Snapshot`'s view) are dropped: the window's
-- snapshot is the API's `mvccImage_snapshot.law` (`srvApi.snapImageG`).


/-- **`s.KV().Commit()`'s contract from the API's** (strict M1, 2026-11-06: `KV.Commit.contract` at
the KV's dynamic type, `shapes.law`; until then `store.Commit` over the store's sole writer): for
the thread's token, (the reader tokens, 2026-11-06) a reader token of the store, a share of the store's backend, a request `X ⇒ Y` the storage serves
(`storageReq`) and a frame `F`. -/
theorem srvKVCommitOk_of_kv [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (kv : GoInterface) (γ : mvcc.api.MvccName) (q : Qp) (B : mvcc.api.MvccStorage)
    (Pk X Y F : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      □ mvcc.api.isMvcc kv γ ⊢
      srvKVCommitOk kv
        iprop(mvcc.api.mvccReaders γ 1 ∗ mvcc.api.mvccBackend γ q B Pk ∗ X ∗
          mvcc.api.storageReq B Pk X Y ∗ F)
        iprop(mvcc.api.mvccReaders γ 1 ∗ mvcc.api.mvccBackend γ q B Pk ∗ Y ∗ F) := by
  iintro ⟨#Hpkg, #Hkv⟩
  ihave %Hsh := hsh.1 kv γ $$ Hkv
  obtain ⟨ty, v, rfl, -, -, -, -, -, -, -, -, hC, -⟩ := Hsh
  iunfold srvKVCommitOk
  iexists ⟨ty, v⟩
  isplitr
  · ipureintro; rfl
  iintro %Φ !> ⟨Hmr, Hb, HX, #Hrq, HF⟩ HΦ
  -- (d6 (3b) step 3) the contract's relational request at the constant post; the synced data dropped
  ihave Hrq' := mvcc.api.storageReqD_of_storageReq B Pk X Y $$ Hrq
  iapply (hC γ q B Pk X (fun _ => Y)) $$ [Hmr Hb HX Hrq']
  · iframe #; iframe
  iintro !> ⟨Hmr, Hb, %D, HY, -⟩
  iapply HΦ
  iframe

/-! ## The stored-index window (D22, 2026-10-23)

`notes/decisions.md`, "D22 the stored-index window carried out". Between `s.KV().Commit()` and
`s.be.Snapshot()` the apply thread holds the protocol frozen at its state `s` (`consFrozen`): its
`Commit()` asks the backend's hooks (`backend.commitReq`) to trade its state for `freezeY γA s` at
the consistent index's save (`commit_freeze_au`), every commit until it closes the window
(`unfreeze`) stores `s.k` again, and the snapshot's observation reads `s.k` in the committed meta
keys (`snapObs_window`): the image's index half (`imageAt_of_snap`'s `hci`, `htm`). -/

/-- **The apply thread's request over the server's backend** (`backend.commitReq`): the backend
whose hooks are the server's `BackendHooks` `bh` over the consistent index `ci` (as
`backend_server_hooks` makes it) serves `applyThread γA s ⇒ freezeY γA s` for a state `s` with
nothing in flight. -/
theorem commitReq_freeze
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (cl : Cluster) (γA : ApplyNames) (ci : Loc) (γ : backend.BNames) (P : backend.BParams) (W : IProp GF)
    (b bh lgh : Loc) (hP : ciKeys P) (hH : storage.hooksParams P) (s : ApplyState)
    (hps : s.pending = false) (Lk : TLink GF := TLink.triv) (qo : Option Qp := none) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty,
          #ci⟩ lgh ∗
      backend.isBackendNH γ P W (batchLockInv γA (metaTMR cl γA.ph γ P)) b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (metaTMR cl γA.ph γ P)) (batchLockInv γA (metaTMR cl γA.ph γ P))
        iprop(True) b ∗
      isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      -- (D11 (b) layer 2) at the server's hooks' held resources (`hooksReq_backendHooks`)
      backend.commitReq γ P (batchLockInv γA (metaTMR cl γA.ph γ P)) (batchLockInv γA (metaTMR cl γA.ph γ P))
        iprop(True) b (applyThreadOpt γA qo s) (freezeYOpt γA qo s) := by
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hnh, #HbS, #Hci, #Htp, #Hinv⟩
  ihave #Hb := backend.isBackendS_isBackend γ P W _ _ _ b $$ HbS
  iunfold backend.isBackendNH at Hnh
  icases Hnh with ⟨%t, %rt, %tm, %db, %lg, #Ht, -, -, -, -, #Hhk, -⟩
  unfold backend.commitReq
  iright
  iexists t, storage.hooksIface bh
  iframe Ht Hhk
  iapply hooksReq_backendHooks hOn γ P W _ b t bh _ lgh hH
  iframe Hspkg Hbpkg Hsch Hh Hb Ht
  iapply ci_saveFreeze (Lk := Lk) (Rw := Rw) (qo := qo) cl hSave hPut hUR hID hName hSafe γA ci γ P W _ b t hP hH s hps
  iframe #

/-- (d6 (3b) step 3, §1.10, 2026-12-07) **The apply thread's request, relational** (`backend.commitReqD`):
`commitReq_freeze`'s request with its post at the data `D` the commit commits, whose meta keys hold the frozen
index (`ciEff γA s.k`) and some term. The hooks' post is `freezeY γA s` (`commitReq_freeze`), and under the batch lock
the lock's half of the stored index's mirror agrees with `freezeY`'s quarter, and the lock's meta-keys resource
(`metaTMR_agree`) with the session's data. -/
theorem commitReqD_freeze
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (cl : Cluster) (γA : ApplyNames) (ci : Loc) (γ : backend.BNames) (P : backend.BParams) (W : IProp GF)
    (b bh lgh : Loc) (hP : ciKeys P) (hH : storage.hooksParams P) (s : ApplyState)
    (hps : s.pending = false) (Lk : TLink GF := TLink.triv) (qo : Option Qp := none) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty,
          #ci⟩ lgh ∗
      backend.isBackendNH γ P W (batchLockInv γA (metaTMR cl γA.ph γ P)) b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (metaTMR cl γA.ph γ P)) (batchLockInv γA (metaTMR cl γA.ph γ P))
        iprop(True) b ∗
      isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReqD γ P (batchLockInv γA (metaTMR cl γA.ph γ P)) (batchLockInv γA (metaTMR cl γA.ph γ P))
        iprop(True) b (applyThreadOpt γA qo s)
        (fun D => iprop(freezeYOpt γA qo s ∗ ⌜∃ t : w64, metaIs D (ciEff γA s.k, t)⌝)) := by
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hnh, #HbS, #Hci, #Htp, #Hinv⟩
  ihave #Hb := backend.isBackendS_isBackend γ P W _ _ _ b $$ HbS
  iunfold backend.isBackendNH at Hnh
  icases Hnh with ⟨%t, %rt, %tm, %db, %lg, #Ht, -, -, -, -, #Hhk, -⟩
  unfold backend.commitReqD
  iright
  iexists t, storage.hooksIface bh
  iframe Ht Hhk
  iapply backend.hooksReqD_of_hooksReq γ P _ _ _ b t _ _ (freezeYOpt γA qo s) _ (fun st => by
    iintro ⟨Hl, Hpk, Hfz⟩
    iunfold batchLockInv at Hpk
    icases Hpk with ⟨%mm, Hmt, HTM, Htok, Hreg, Hterm⟩
    rw [freezeYOpt_eq_Q] at *
    iunfold freezeYQ at Hfz
    icases Hfz with ⟨Hst, Hmt4, Hfzt, Hcur⟩
    icombine Hmt Hmt4 gives %Heq
    obtain ⟨_, hmm⟩ := Heq
    icases metaTMR_agree cl γA.ph γ hP b st mm $$ [$Hl $HTM] with ⟨Hl, Hk, %Hm, Hck, #Hr, HIr⟩
    imodintro
    iframe Hl
    isplitl [Hmt Hk Hck HIr Htok Hreg Hterm]
    · iunfold batchLockInv
      iexists mm
      iframe Hmt Htok Hreg Hterm
      rw [metaTMR_unfold]
      iframe HIr
      iexists st.S
      unfold metaCk
      iframe Hk Hck Hr
      ipureintro; exact Hm
    iunfold freezeYQ
    iframe Hst Hmt4 Hfzt Hcur
    ipureintro
    refine ⟨mm.2, ?_⟩
    rw [← hmm]
    exact Hm)
  iapply hooksReq_backendHooks hOn γ P W _ b t bh _ lgh hH
  iframe Hspkg Hbpkg Hsch Hh Hb Ht
  iapply ci_saveFreeze (Lk := Lk) (Rw := Rw) (qo := qo) cl hSave hPut hUR hID hName hSafe γA ci γ P W _ b t hP hH s hps
  iframe #



/-- I-L. Request the frozen index at an arbitrary certified raw map. -/
theorem commitReq_freezeAt
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (cl : Cluster) (γA : ApplyNames) (ci : Loc) (γ : backend.BNames) (P : backend.BParams) (W : IProp GF)
    (b bh lgh : Loc) (hP : ciKeys P) (hH : storage.hooksParams P) (s : ApplyState)
    (hps : s.pending = false) (Lk : TLink GF)
    (Pr : GMap GoString backend.BktData → IProp GF) (Hk : backend.Data → IProp GF)
    (qo : Option Qp := none)
    -- (I-L; option (b), applyAll's callees, 2026-12-14) the index's pair predicate and its projection to `srvCIP`
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP cl)
    (hCP : ∀ greg gdn k tm rt, CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt := by
      intros; iintro H; iexact H) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty,
          #ci⟩ lgh ∗
      backend.hooksAt b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (metaTMR cl γA.ph γ P)) (batchLockInv γA (metaTMR cl γA.ph γ P))
        iprop(True) b Pr Hk ∗ srvFreezeCert γA P Pr Hk ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      -- (D11 (b) layer 2) at the server's hooks' held resources (`hooksReq_backendHooks`)
      backend.commitReq γ P (batchLockInv γA (metaTMR cl γA.ph γ P)) (batchLockInv γA (metaTMR cl γA.ph γ P))
        iprop(True) b (applyThreadOpt γA qo s) (freezeYOpt γA qo s) Pr Hk := by
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hhk, #HbS, #Hcap, #Hci, #Htp, #Hinv⟩
  ihave #Hb := backend.isBackendS_isBackend γ P W _ _ _ b Pr $$ HbS
  iunfold backend.isBackendS at HbS
  icases HbS with ⟨%t, %rt, %tm, %db, %lg, %h, #Ht, -⟩
  iunfold backend.hooksAt at Hhk
  unfold backend.commitReq
  iright
  iexists t, storage.hooksIface bh
  iframe Ht Hhk
  iapply hooksReq_backendHooksR hOn γ P W _ b t bh _ lgh hH _ _ Pr Hk Hk
  iframe Hspkg Hbpkg Hsch Hh Hb Ht
  isplitr
  · iapply ci_saveFreezeReq (Lk := Lk) (Rw := Rw) (qo := qo) cl hSave hPut hUR hID hName hSafe γA ci γ P W _ b t hP hH s hps (Pr := Pr) (Hs := Hk) (CIP := CIP) (hCP := hCP)
    iframe #
  iunfold srvFreezeCert at Hcap
  icases Hcap with ⟨-, #Hlast⟩
  iexact Hlast

/-- I-L. The same request at the actual data saved by the backend. -/
theorem commitReqD_freezeAt
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (cl : Cluster) (γA : ApplyNames) (ci : Loc) (γ : backend.BNames) (P : backend.BParams) (W : IProp GF)
    (b bh lgh : Loc) (hP : ciKeys P) (hH : storage.hooksParams P) (s : ApplyState)
    (hps : s.pending = false) (Lk : TLink GF)
    (Pr : GMap GoString backend.BktData → IProp GF) (Hk : backend.Data → IProp GF)
    (qo : Option Qp := none)
    -- (I-L; option (b), applyAll's callees, 2026-12-14) the index's pair predicate and its projection to `srvCIP`
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP cl)
    (hCP : ∀ greg gdn k tm rt, CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt := by
      intros; iintro H; iexact H) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty,
          #ci⟩ lgh ∗
      backend.hooksAt b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (metaTMR cl γA.ph γ P)) (batchLockInv γA (metaTMR cl γA.ph γ P))
        iprop(True) b Pr Hk ∗ srvFreezeCert γA P Pr Hk ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReqD γ P (batchLockInv γA (metaTMR cl γA.ph γ P)) (batchLockInv γA (metaTMR cl γA.ph γ P))
        iprop(True) b (applyThreadOpt γA qo s)
        (fun D => iprop(freezeYOpt γA qo s ∗ ⌜∃ t : w64, metaIs D (ciEff γA s.k, t)⌝)) Pr Hk := by
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hhk, #HbS, #Hcap, #Hci, #Htp, #Hinv⟩
  ihave #Hb := backend.isBackendS_isBackend γ P W _ _ _ b Pr $$ HbS
  iunfold backend.isBackendS at HbS
  icases HbS with ⟨%t, %rt, %tm, %db, %lg, %h, #Ht, -⟩
  iunfold backend.hooksAt at Hhk
  unfold backend.commitReqD
  iright
  iexists t, storage.hooksIface bh
  iframe Ht Hhk
  iapply backend.hooksReqD_of_hooksReq γ P _ _ _ b t _ _ (freezeYOpt γA qo s) _ (fun st => by
    iintro ⟨Hl, Hpk, Hfz⟩
    iunfold batchLockInv at Hpk
    icases Hpk with ⟨%mm, Hmt, HTM, Htok, Hreg, Hterm⟩
    rw [freezeYOpt_eq_Q] at *
    iunfold freezeYQ at Hfz
    icases Hfz with ⟨Hst, Hmt4, Hfzt, Hcur⟩
    icombine Hmt Hmt4 gives %Heq
    obtain ⟨_, hmm⟩ := Heq
    icases metaTMR_agree cl γA.ph γ hP b st mm $$ [$Hl $HTM] with ⟨Hl, Hk, %Hm, Hck, #Hr, HIr⟩
    imodintro
    iframe Hl
    isplitl [Hmt Hk Hck HIr Htok Hreg Hterm]
    · iunfold batchLockInv
      iexists mm
      iframe Hmt Htok Hreg Hterm
      rw [metaTMR_unfold]
      iframe HIr
      iexists st.S
      unfold metaCk
      iframe Hk Hck Hr
      ipureintro; exact Hm
    iunfold freezeYQ
    iframe Hst Hmt4 Hfzt Hcur
    ipureintro
    refine ⟨mm.2, ?_⟩
    rw [← hmm]
    exact Hm)
  iapply hooksReq_backendHooksR hOn γ P W _ b t bh _ lgh hH _ _ Pr Hk Hk
  iframe Hspkg Hbpkg Hsch Hh Hb Ht
  isplitr
  · iapply ci_saveFreezeReq (Lk := Lk) (Rw := Rw) (qo := qo) cl hSave hPut hUR hID hName hSafe γA ci γ P W _ b t hP hH s hps (Pr := Pr) (Hs := Hk) (CIP := CIP) (hCP := hCP)
    iframe #
  iunfold srvFreezeCert at Hcap
  icases Hcap with ⟨-, #Hlast⟩
  iexact Hlast



/-- What the snapshot's observation finds of the committed meta keys in the window at `k`: the
consistent index `k` and some term. -/
def ciObs (k : w64) (d : GMap (GoString × GoString) GoString) : Prop :=
  d.lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
      go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes) = encMeta k ∧
    ∃ t : w64, d.lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
      go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes) = encMeta t

/-- (keepfix (c) step 1, G5) `ciObs` with the term key at a given term `tk`, unless the index is 0. -/
def ciObsT (k tk : w64) (d : GMap (GoString × GoString) GoString) : Prop :=
  ciObs k d ∧ (k = W64 0 ∨ d.lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
      go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes) = encMeta tk)

/-- **The snapshot's observation in the window, with the stored pair's row** (`mvccImage_snapshot.law`'s `Q`
when pure, `snapObsA`; strict M1, 2026-11-06: over the API's snapshot, which hands the observation the batch
lock's invariant `Pk`, the hook keys and the tracked buckets, no view; until then `snapObs_window`): with the
server's batch-lock resource as the hooks' (`batchLockInv` at `metaTMR cl γA.ph`), the window's `freezeY γA s`,
the apply thread's half of the tracked buckets at `rb` (the cluster's idle, the part `SR`) and a part `SA` lent
at `ra` (#7-on: the auth buckets), a commit's hook keys hold `ciEff γA s.k` (`ciObs`; `s.k` itself unless `ci`
is 0, then the keys the backend was opened with), its tracked buckets in the cluster's and `SR` are `rb`'s, in
`SA` `ra`'s; (keepfix (c) step 1, S5) and the stored term `t` the committed entry's at `ciEff γA s.k` (or that
index 0: `metaTMR`'s row), persistent. (R4, 2026-11-07: `lean`'s `snapObs_window` without F2's view,
`pvHalf`/`ckHalf` and frame `QF`; until then the plain part `¬ clusterBkts` and no lent part.) -/
theorem snapObsAR (cl : Cluster) (γA : ApplyNames) (γ : backend.BNames) (P : backend.BParams) (hP : ciKeys P)
    (s : ApplyState) (SR : GoString → Prop) (rb : GMap GoString backend.BktData)
    (SA : GoString → Prop) (ra : GMap GoString backend.BktData)
    (d : GMap (GoString × GoString) GoString) (r : GMap GoString backend.BktData) (c : w64)
    (qo : Option Qp := none) {qc : Qp} :
    iprop(freezeYOpt γA qo s ∗ iprop(backend.rbOwnIn γ membership.clusterBkts rb ∗
        backend.rbPart γ SR rb ∗ backend.rbPart γ SA ra) ∗
        dghostVar γA.ph.ck (DFrac.own qc) c) -∗
      batchLockInv (GF := GF) γA (metaTMR cl γA.ph γ P) -∗ backend.hkOwn γ d -∗ backend.rbOwn γ r -∗
      ⌜ciObs (ciEff γA s.k) d ∧
        (∀ n, (membership.clusterBkts n ∨ SR n) → r.lookup n = rb.lookup n) ∧
        (∀ n, SA n → r.lookup n = ra.lookup n) ∧
        -- (claim tie step 4, A3) the claim key's number the apply thread's (`metaCk`'s agreement)
        claimNum (d.lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
          go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes)) = c⌝ ∗
      ∃ t : w64, ⌜d.lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
          go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes) = encMeta t⌝ ∗
        □ (⌜ciEff γA s.k = W64 0⌝ ∨ srvCIPair cl (ciEff γA s.k) t) := by
  iintro ⟨HY, Hrb, Hck⟩ Hbl Hhk Hr
  rw [freezeYOpt_eq_Q]
  iunfold freezeYQ at HY
  icases HY with ⟨-, Hmq, -⟩
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, -⟩
  icombine Hmt Hmq gives %Hm1
  iunfold metaTMR at HTM
  icases HTM with ⟨⟨%S, Hk, %HmS, HckL, #Hrow, -⟩, -⟩
  ihave %Hcka := dghostVar_agree _ _ _ _ _ $$ HckL Hck
  iunfold backend.hkOwn at Hk Hhk
  icombine Hk Hhk gives %Hd
  -- (2026-11-02, the backend-auth-split stage) the cluster's buckets idle, the others a part:
  -- each agrees with the batch lock's
  icases Hrb with ⟨Hrc, Hrn, Hra⟩
  iunfold backend.rbOwn at Hr
  icases backend.rbOwnIn_agree γ membership.clusterBkts (fun _ => True) rb r $$ [$Hrc $Hr]
    with ⟨-, Hr, %Hr1⟩
  icases backend.rbPart_agree γ SR (fun _ => True) rb r $$ [$Hrn $Hr]
    with ⟨-, Hr, %Hr2⟩
  icases backend.rbPart_agree γ SA (fun _ => True) ra r $$ [$Hra $Hr]
    with ⟨-, -, %Hr3⟩
  have Hrr : ∀ n, (membership.clusterBkts n ∨ SR n) → r.lookup n = rb.lookup n := fun n h =>
    h.elim (fun h => (Hr1 n h trivial).symm) (fun h => (Hr2 n h trivial).symm)
  obtain ⟨-, Hm1⟩ := Hm1
  obtain ⟨-, Hd⟩ := Hd
  subst Hd
  have hT : (backend.hkData P S).lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
      go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes) = encMeta mm.2 := by
    rw [backend.hkData_lookup, ciKeys_hk hP (Or.inr rfl)]
    simp only [↓reduceIte]
    exact HmS.2
  have hcl' := Hcka
  unfold claimOfP at hcl'
  isplitr
  · ipureintro
    refine ⟨⟨?_, mm.2, hT⟩, Hrr, fun n h => (Hr3 n h trivial).symm, hcl'⟩
    rw [backend.hkData_lookup, ciKeys_hk hP (Or.inl rfl)]
    simp only [↓reduceIte]
    rw [HmS.1, Hm1]
  iexists mm.2
  isplitr
  · ipureintro; exact hT
  iintro !>
  rw [← Hm1]
  icases Hrow with (%h0 | #Hrow)
  · ileft; ipureintro; exact h0
  · iright; iexact Hrow

/-- **The snapshot's observation in the window** (`mvccImage_snapshot.law`'s `Q`, pure): `snapObsAR`'s, with the
stored term the caller's `tk` when the caller holds the committed pair at `ciEff γA s.k` (`ciObsT`: two
committed pairs at one index agree, `srvCIPair_agree`). -/
theorem snapObsA (cl : Cluster) (γA : ApplyNames) (γ : backend.BNames) (P : backend.BParams) (hP : ciKeys P)
    (s : ApplyState) (tk : w64) (SR : GoString → Prop) (rb : GMap GoString backend.BktData)
    (SA : GoString → Prop) (ra : GMap GoString backend.BktData) (c : w64) (qo : Option Qp := none) {qc : Qp} :
    ⊢ □ (⌜ciEff γA s.k = W64 0⌝ ∨ srvCIPair (GF := GF) cl (ciEff γA s.k) tk) -∗
      □ (∀ (d : GMap (GoString × GoString) GoString) (r : GMap GoString backend.BktData),
        iprop(freezeYOpt γA qo s ∗ iprop(backend.rbOwnIn γ membership.clusterBkts rb ∗
          backend.rbPart γ SR rb ∗ backend.rbPart γ SA ra) ∗
          dghostVar γA.ph.ck (DFrac.own qc) c) -∗
          batchLockInv (GF := GF) γA (metaTMR cl γA.ph γ P) -∗ backend.hkOwn γ d -∗ backend.rbOwn γ r -∗
          ⌜ciObsT (ciEff γA s.k) tk d ∧
            (∀ n, (membership.clusterBkts n ∨ SR n) → r.lookup n = rb.lookup n) ∧
            (∀ n, SA n → r.lookup n = ra.lookup n) ∧
            claimNum (d.lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
              go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes)) = c⌝) := by
  iintro #Hpk !> %d %r HYR Hbl Hhk Hr
  icases snapObsAR cl γA γ P hP s SR rb SA ra d r c qo $$ HYR Hbl Hhk Hr with ⟨%Hob, %t, %ht, #Hrow⟩
  ihave %Hterm : ⌜ciEff γA s.k = W64 0 ∨ t = tk⌝ $$ []
  · icases Hpk with (%h0 | #Hpk)
    · ipureintro; left; exact h0
    icases Hrow with (%h0 | #Hrow)
    · ipureintro; left; exact h0
    ihave %He := srvCIPair_agree cl (ciEff γA s.k) t tk $$ [$Hrow $Hpk]
    ipureintro; right; exact He
  ipureintro
  refine ⟨⟨Hob.1, Hterm.imp_right (fun (h : t = tk) => h ▸ ht)⟩, Hob.2⟩

-- (the mvcc merge, 2026-11-06) `lean`'s `srvBeSnapOk_window` (over `backend.Snapshot`) and
-- `soleWriter_idxWf` (mvcc's sole writer) are dropped with F2's route.
/-- **The backend with its hooks field known** (`isBackendNH`, what `commitReq_freeze` takes): the
backend's contract and its `hooks` field (`backend.hooksAt`, the creation specs'). -/
theorem isBackendNH_of_hooksAt (γ : backend.BNames) (P : backend.BParams) (W Pk : IProp GF)
    (b : Loc) (h : GoInterface) :
    backend.isBackendS (GF := GF) γ P W Pk Pk iprop(True) b ∗ backend.hooksAt b h ⊢
      backend.isBackendNH γ P W Pk b h := by
  -- (D11 (b) layer 2) the backend at the hooks' held resource `Pk` and the trivial `Pr`: its commit invariant is the
  -- plain one (`cmtInvM_of_MH_true`)
  iintro ⟨#Hb, #Hh⟩
  iunfold backend.isBackendS at Hb
  iunfold backend.hooksAt at Hh
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h', #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, -, -, #H11, #H12,
    #H13, #H14, #H15, #H16, #H17, #H18, %H19, #H20, %H21, #Hhkc, ⟨%md, #Hc, #Htg⟩⟩
  iunfold backend.isBackendNH
  iintro !>
  iexists t, rt, tm, db, lg
  ihave #Hc' := backend.cmtInvM_of_MH_true γ P W Pk md $$ Hc
  iframe H1 H2 H3 H4 H5 Hh H7 H8 H11 H12 H13 H14 H15 H16 H17 H18 H20 Hhkc
  isplitr
  · ipureintro; exact H19
  isplitr
  · ipureintro; exact H21
  iexists md
  iframe Hc' Htg



/-! ## The merged snapshot (2026-10-31, S1) -/

/-- **A bag's nonblocking receive**: whatever the bag holds, a value received carries `P`. (A fact
of Perennial's bag idiom, `Bag.lean`, beside `bag_recv_au`: `notes/perennial-changes.md`.) -/
theorem chanBag_nbRecv (γ : ChanNames) (ch : Loc) (P : Loc → IProp GF)
    (Φ : Loc → Bool → IProp GF) :
    isChanBag γ ch P ⊢ (∀ v, P v -∗ Φ v true) -∗ nonblockingRecvAuInner γ Loc Φ := by
  rw [isChanBag_unseal]; unfold isChanBagDef nonblockingRecvAuInner
  iintro ⟨-, #Hinv⟩ HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  unfold chanBagInv
  icases Hi with ⟨%s, Hoc0, Hi⟩
  iexists s
  iframe Hoc0
  rcases s with (_ | ⟨v, rest⟩) | _ | v | _ | _ | _ | (_ | ⟨_, _⟩)
  all_goals dsimp only
  case Buffered.cons =>
    iintro Hoc
    icases BigSepL.bigSepL_cons.1 $$ Hi with ⟨HP, Hi⟩
    imod Hmask with -
    imod Hclose $$ [Hoc Hi] with -
    · inext; iexists .Buffered rest; iframe
    imodintro
    iapply HΦ $$ HP
  case SndPending =>
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc] with -
    · inext; iexists .RcvCommit; iframe
    imodintro
    iapply HΦ $$ Hi
  all_goals first | itrivial | (iexfalso; iexact Hi)

/-- Two read-only views of a conf state agree. -/
theorem csPts_agree (p : Loc) (c1 c2 : ConfStateM) (al1 al2 : Bool) :
    csPts (GF := GF) p DFrac.discard c1 al1 ∗ csPts p DFrac.discard c2 al2 ⊢ ⌜c1 = c2⌝ := by
  iintro ⟨H1, H2⟩
  iunfold csPts at H1 H2
  icases H1 with ⟨%sv1, %sl1, %so1, %sn1, %pa1, -, HV1, Hv1, HL1, Hl1, HO1, Ho1, HN1, Hn1, HA1,
    #cA1, -, -⟩
  icases H2 with ⟨%sv2, %sl2, %so2, %sn2, %pa2, -, HV2, Hv2, HL2, Hl2, HO2, Ho2, HN2, Hn2, HA2,
    #cA2, -, -⟩
  icombine HV1 HV2 gives %e1
  icombine HL1 HL2 gives %e2
  icombine HO1 HO2 gives %e3
  icombine HN1 HN2 gives %e4
  icombine HA1 HA2 gives %e5
  subst e1 e2 e3 e4 e5
  ihave %f1 := ownSlice_agree _ _ _ _ _ $$ Hv1 Hv2
  ihave %f2 := ownSlice_agree _ _ _ _ _ $$ Hl1 Hl2
  ihave %f3 := ownSlice_agree _ _ _ _ _ $$ Ho1 Ho2
  ihave %f4 := ownSlice_agree _ _ _ _ _ $$ Hn1 Hn2
  ihave %f5 : ⌜c1.AutoLeave' = c2.AutoLeave'⌝ $$ []
  · iapply cellRO_agree pa1
    isplit
    · iexact cA1
    · iexact cA2
  ipureintro
  cases c1; cases c2
  simp_all

/-- A conf state read back from a nested pointer (`createMergedSnapshotMessage`'s `csOpt`) is the
one a read-only view of it holds. -/
theorem csOpt_agree (p : Loc) (c1 c2 : ConfStateM) :
    csOpt (GF := GF) p DFrac.discard c1 ∗ csPts p DFrac.discard c2 false ⊢ ⌜c1 = c2⌝ := by
  iintro ⟨H1, H2⟩
  iunfold csOpt at H1
  icases H1 with (%Hn | H1)
  · iunfold csPts at H2
    icases H2 with ⟨%sv, %sl, %so, %sn, %pa, %Hnn, -⟩
    exact absurd Hn.1 Hnn
  · iapply csPts_agree p c1 c2 false false
    iframe H1 H2

/-- **A `MsgSnap` the server's node sent has a snapshot past index `0`**: its certificate
(`sentMsg_snapshot`) is of a non-empty committed log (`snapshotCert_made`). -/
theorem srv_sentSnap_pos (γr : ReadNames) (sid : w64) (st : MsgSt) (sv : SnapshotM)
    (hty : st.msg.Type' = MsgSnap) (hsv : st.snap = some sv) :
    letI := srvStor (GF := GF) γr.raft.raft
    srvRaftLogInv (GF := GF) γr.raft ∗ sentMsg γr.raft.raft.cl srvClusterN sid st ⊢
      ⌜0 < uint.Z sv.Metadata'.Index'⌝ := by
  letI := srvStor (GF := GF) γr.raft.raft
  iintro ⟨#Hinv, #Hs⟩
  ihave ⟨%sv0, %Hsv0, #Hk⟩ := sentMsg_snapshot _ _ _ _ hty $$ Hs
  rw [hsv] at Hsv0
  cases Hsv0
  iunfold srvRaftLogInv at Hinv
  icases Hinv with ⟨-, #Hcl, -⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨#Hc, -⟩
  ihave ⟨%l, %m, -, -, -, %Hf⟩ := snapshotCert_made _ _ _ $$ [Hc Hk]
  · iframe Hc Hk
  ipureintro
  obtain ⟨hl, ht, -⟩ := Hf
  simp only [snapTrip, snapId] at hl ht
  rcases l with _ | ⟨e, l⟩
  · simp at ht
  · simp only [List.length_cons] at hl
    have := uint_nat_eq sv.Metadata'.Index'
    omega

/-- The frozen entry's index is below `2 ^ 61` (`memLog_bound`). -/
theorem srvFrozenTerm_bound (γs : MemStorNames) (ai at' : w64) :
    srvFrozenTerm (GF := GF) γs ai at' ⊢ ⌜uint.Z ai < 2 ^ 61⌝ := by
  iintro #Hft
  iunfold srvFrozenTerm at Hft
  icases Hft with (%H0 | ⟨%e, #He, -⟩)
  · ipureintro; have := uint_nat_eq ai; omega
  ihave %Hb := memLog_bound γs (uint.nat ai) DFrac.discard [e] $$ He
  ipureintro
  rcases Hb with h | h
  · cases h
  · have := uint_nat_eq ai; simp only [List.length_singleton] at h; omega

/-- (I-R; W02 `hBF`) **The destination's entered certificate, from the sender's peer evidence**: on the server's
cluster (fixed membership, `srv_confFixed`), raft's founder law (`nodePeerEvidence_fixed`) turns what a `MsgSnap`'s
sender certifies of its destination into the receiver's `nodeSnapStepped` (`srvMerged_bundle`'s input). -/
theorem srv_snapStepped_of_peer (γ : ServerRaftNames) (k : w64) (b : Bool) :
    letI := srvStor (GF := GF) γ.raft;
    ⊢ srvRaftLogInv γ -∗ □ (⌜0 < γ.raft.cl.bootLen ∧ b = true⌝ -∗ nodePeerEvidence γ.raft.cl k) ={⊤}=∗
      nodeSnapStepped γ.raft.cl k b := by
  letI := srvStor (GF := GF) γ.raft
  iintro #Hinv #Hp
  by_cases hc : 0 < γ.raft.cl.bootLen ∧ b = true
  · ihave #He := Hp $$ %hc
    ihave #Hfix := srv_confFixed γ ⊤ (fun _ _ => CoPset.mem_full) (fun _ _ => CoPset.mem_full) $$ Hinv
    iunfold srvRaftLogInv at Hinv
    icases Hinv with ⟨-, #Hcl, -⟩
    iunfold srvClusterOk at Hcl
    icases Hcl with ⟨#Hcl, -, #Hca, -⟩
    imod nodePeerEvidence_fixed γ.raft.cl srvClusterN _ k $$ Hcl Hca Hfix He with #Hent
    imodintro
    iapply nodeSnapStepped_intro
    iintro !> %_
    iexact Hent
  · imodintro
    iapply nodeSnapStepped_intro
    iintro !> %h
    exact absurd h hc

/-- (I-R; W02 `hBF`) **A sent `MsgSnap`'s destination entered** (`srvMerged_bundle`'s input): the sender's evidence
(`sentMsg_peer`) through `srv_snapStepped_of_peer`. -/
theorem srv_snapStepped_of_sent (γ : ServerRaftNames) (sid : w64) (st : MsgSt) (hty : st.msg.Type' = MsgSnap) :
    letI := srvStor (GF := GF) γ.raft;
    ⊢ srvRaftLogInv γ -∗ sentMsg γ.raft.cl srvClusterN sid st ={⊤}=∗ nodeSnapStepped γ.raft.cl st.msg.To' true := by
  letI := srvStor (GF := GF) γ.raft
  iintro #Hinv #Hs
  ihave #Hp := sentMsg_peer γ.raft.cl srvClusterN sid st $$ Hs
  iapply srv_snapStepped_of_peer γ st.msg.To' true $$ Hinv
  iintro !> %hc
  iapply Hp
  ipureintro; exact ⟨hc.1, hty⟩

/-- **The merged message as the network's snapshot bundle** (`netSnapBundle`, `sendMergedSnap`'s
premise): read-only, of a `MsgSnap` the node `sid` sent (`srv_merged_sent`), with new credits (a
`MsgSnap` is no `MsgProp`, `msgCredits_intro`), the reader's streams of the image `D`, and the
image's certificate at the snapshot's index (`merged_image`); (raft-entsize [r3c], 2026-11-10) at
the content `createMergedSnapshotMessage` gives (`msgSzC False`). -/
theorem srvMerged_bundle (γ : SrvRaft) (ml : Loc) (rc : GoInterface) (st : MsgSt) (sid : w64)
    (c : ConfStateM) (ai at' : w64) (D : backend.Data) (hty : st.msg.Type' = MsgSnap) :
    letI := srvStor (GF := GF) γ
    msgOwn ml DFrac.discard (mergedSt st c ai at') ∗ msgSzC False ml (mergedSt st c ai at') ∗
      sentMsg γ.cl srvClusterN sid { st with snap := some (memSnapMade ai at' c []) } ∗
      nodeSnapStepped γ.cl st.msg.To' true ∗
      (∃ T : Nat, ⧖ T ∗
        backend.readerStreams rc (fun bs => backend.boltImage bs D ∧ backend.boltImageLe bs T)) ∗
      □ (srvNet (GF := GF) γ).img ai D ⊢ |==> netSnapBundle (srvNet γ) ml rc := by
  have hP : (mergedSt st c ai at').msg.Type' ≠ MsgProp := by
    simp only [mergedSt]; rw [hty]; simp [MsgSnap, MsgProp]
  letI := srvStor (GF := GF) γ
  rw [show ({ st with snap := some (memSnapMade ai at' c []) } : MsgSt) = mergedSt st c ai at'
    from rfl]
  iintro ⟨#Hm, #Hsw, #Hs, #Hpeer, ⟨%T, #HT, Hrs⟩, #Himg⟩
  ihave %Hsh := sentMsg_shape γ.cl srvClusterN sid _ $$ Hs
  imod msgCredits_intro γ.cl srvClusterN (mergedSt st c ai at')
    hP with HO
  imodintro
  iunfold netSnapBundle
  iexists mergedSt st c ai at', SnapshotM.mk [] (SnapshotMetadataM.mk c ai at'), D, T
  iframe Hm Hsw HT Hrs Himg
  isplitr
  · iintro !>
    simp only [srvNet]
    iexists sid; iframe Hs
    simp only [mergedSt, hty, decide_true]
    iexact Hpeer
  isplitl [HO]
  · simp only [srvNet]; iexact HO
  ipureintro
  exact ⟨by simp only [mergedSt]; exact hty, rfl, Hsh.1.2.2.2.2.2.2.2⟩

-- (the mvcc merge, 2026-11-06) `lean`'s `apply.cmpObs`, `apply.windowObs`,
-- `apply.windowObs_image`, `mergedObs`, `mergedObs_of_M` and `mergedObsM_of_obs` (over mvcc's
-- internals: the sole writer's pin, `lateWD`, `keyImageM`, `bucketMap`) are dropped.
-- MERGE-TODO(close): `mergedObsM_of_obs` was shared with the stop image (`StopImage.stop_mergedObs`,
-- R2b-3d stage 3, step 3), to restate there (its rest-bucket part is `bkRestAtM_of_obs` below).

/-- **The gated rest observation from the snapshot's tracked buckets** (the window at `srvRest`'s
image, either arm). -/
theorem bkRestIf_of_rb {P : backend.BParams} (hRB : ∀ n ∈ restBuckets, P.RB n = true)
    (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel) (f : w64 → w64) (D : backend.Data)
    (hrb : backend.rbData P D = (apply.restLeasesWith f (srvIds E (appliedTable γr A).ids)
      (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A))).bk)
    (hfb : E.lg = true → leaseTTLsGeReq (appliedTable γr A) f ∧ leaseTTLsMt E.mt (appliedTable γr A) f)
    (hmt : E.mt = γr.kv.lt.mt) :
    if E.lg then bkRestAtL γr.kv γr.raft.raft.boot (γr.raft.pre ++ A) D
    else bkRestAt γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A) D := by
  unfold srvIds at hrb
  cases h : E.lg
  · simp only [h, Bool.false_eq_true, ↓reduceIte, apply.restLeasesWith_nil] at hrb ⊢
    exact bkRestAt_of_rb hRB hrb
  · simp only [h, ↓reduceIte] at hrb ⊢
    exact bkRestAtL_of_rb hRB f (hmt ▸ hfb h) hrb

/-- **The rest buckets of `D` the committed log's, of the buckets the rest resource holds in the
mode `M`** (the auth-on snapshot plan's P5, 2026-11-03): `bkRestAt` at the cluster's buckets and
`restSet M`'s, which in `on` leaves out the auth store's (whose contents are the auth realization's,
not the rest model's); with the records of the leases `T` at some TTLs (the lease-grant stage's
`bkRestAtL`; `T` empty in a cluster that grants none), (the lease-expiry plan's S2–S4, Q-S6 (A-ii),
2026-11-05) the TTLs at least the table's requests (`leaseTTLsGeReq`). -/
def bkRestAtM (mt : w64) (M : auth.AuthMode) (T : LeaseTable) (c0 : w64) (bootLog : List EntryM)
    (L : List EntryModel) (D : backend.Data) : Prop :=
  ∃ f : w64 → w64, (leaseTTLsGeReq T f ∧ leaseTTLsMt mt T f) ∧ ∀ n ∈ restBuckets, (membership.clusterBkts n ∨ restSet M n) →
    D.lookup n = (apply.restLeasesWith f T.ids (restModel c0 bootLog L)).bk.lookup n

/-- **What the merged snapshot's data is, in the auth mode `M`, in a cluster granting leases or not
(`lg`)** (persistent; the mvcc merge, 2026-11-06: `lean`'s `mergedObsM`, P5 and the lease-grant
stage, with its store part, the key image `keyImageM` at the records and `IdxWf`, replaced by strict
M1's: mvcc's `mvccImage` and `imageStOk`): the consistent index `ai` and some term in `Meta`, the
rest buckets `bkRestAtM M` (the auth ones left out in `on`; with the records of the applied log's
leases in a cluster that grants them), the image, by mvcc's `mvccImage`, of the apply thread's KV
history `log` at its compaction revision `crev` (`mvccImage_snapshot.law` at the writer's state,
`snapImageG`), the writer's state reachable, its history short (`imageStOk`, what the receiver's
`Restore` takes). `mergedCreate_window` makes it (R4, 2026-11-07: until then strict M1's
`mergedImg`, mode off and the lease bucket empty); `merged_image`/`merged_imageOn` turn it into the
network's certificate. -/
def mergedImgM (M : auth.AuthMode) (lg : Bool) (γr : ReadNames) (ai : w64) (A : List EntryModel)
    (log : mvcc.Log) (crev : Int) (D : backend.Data) : IProp GF :=
  iprop(⌜backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta ai ∧
      (∃ t : w64, backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes = encMeta t) ∧
      bkRestAtM γr.kv.lt.mt M (if lg then appliedTableM γr A else []) γr.kv.c0
        γr.raft.raft.boot (γr.raft.pre ++ A) D ∧
      imageStOk log crev ∧
      -- (claim tie step 4, A3, ledger 2026-12-08) the claim key's number the apply thread's claim after `A`
      (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = srvClaimM γr A ∧ mvcc.svKeyOk D)⌝ ∗
    (∃ u : Bool, mvcc.api.mvccImage D log crev u) ∗
    -- (keepfix (c) step 1, G5) the stored pair a committed entry's (the sender's `metaTMR` row, S5): what
    -- the network's certificate carries (`srvImage`'s term row)
    (⌜ai = W64 0⌝ ∨ srvCIPair γr.raft.raft.cl ai (metaTermOf D)))

instance mergedImgM_persistent (M : auth.AuthMode) (lg : Bool) (γr : ReadNames) (ai : w64)
    (A : List EntryModel) (log : mvcc.Log) (crev : Int) (D : backend.Data) :
    Persistent (mergedImgM (GF := GF) M lg γr ai A log crev D) := by
  unfold mergedImgM; infer_instance

/-- **The rest buckets of an observed snapshot** (`lean`'s `mergedObsM_of_obs`'s rest part, which the
stop image shares): the tracked buckets in the cluster's and `restSet M`'s the image of `srvRest`
at the TTLs `f` give `bkRestAtM`'s, at the applied log's leases where the cluster grants them. -/
theorem bkRestAtM_of_obs (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel)
    (d : mvcc.KBReal) (f : w64 → w64) (D : backend.Data)
    (hRB : ∀ n ∈ restBuckets, d.P.RB n = true)
    (hrbD : ∀ n, (membership.clusterBkts n ∨ restSet E.authMode n) →
      (backend.rbData d.P D).lookup n = (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
        (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A))).bk.lookup n)
    (hfb : E.lg = true → leaseTTLsGeReq (appliedTableM γr A) f ∧ leaseTTLsMt E.mt (appliedTableM γr A) f)
    (hmt : E.mt = γr.kv.lt.mt) :
    bkRestAtM γr.kv.lt.mt E.authMode (if E.lg then appliedTableM γr A else []) γr.kv.c0
      γr.raft.raft.boot (γr.raft.pre ++ A) D := by
  refine ⟨f, ?_, fun n hn hs => ?_⟩
  · cases hlg : E.lg
    · exact ⟨leaseTTLsGeReq_nil f, leaseTTLsMt_nil _ f⟩
    · exact hmt ▸ hfb hlg
  · have := hrbD n hs
    simp only [backend.rbData_lookup, hRB n hn, ↓reduceIte] at this
    unfold srvIds at this
    cases hlg : E.lg <;> simp only [hlg, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> exact this

/-- **Nothing lent** (`bkLendW` of no bucket): what the merged snapshot's window takes with the auth
mode off. -/
theorem bkLendW_none (E : apply.AEnv GF) :
    ⊢ bkLendW (GF := GF) E (fun _ => False) (fun _ => True) emp := by
  unfold bkLendW
  iintro %d %_
  imodintro
  iexists iprop(emp)
  isplitr
  · iempintro
  isplitr
  · iintro !> %r Hl Hr
    iframe Hl Hr
    ipureintro; exact ⟨∅, trivial, fun _ h => h.elim⟩
  iintro Hl
  imodintro
  iexact Hl

/-- **The store invariant of a server, in either auth mode** (`srvKVInvsOff`', `srvKVInvs`'s), with
its witness and permit persistent and timeless (`envWitOk`). -/
theorem isServerM_kvStoreInv (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] :
    isServerM (GF := GF) s γ ci TM E ρ γr (Lk := Lk) (PrW := PrW) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ⊢
      □ srvApi.kvStoreInvG E.kv E.γ E.Nx E.Cp E.γs ∗ ⌜envWitOk E⌝ := by
  iintro #H
  iunfold isServerM at H
  icases H with ⟨-, -, -, -, #Hat, -⟩
  iunfold srvAtomicsM at Hat
  icases Hat with ⟨-, -, #Hk⟩
  iunfold srvKVInvsU at Hk
  icases Hk with ⟨#Hk, -⟩
  iunfold srvKVInvs at Hk
  icases Hk with ⟨-, -, -, -, #Hk, %Hw, -⟩
  iframe Hk
  ipureintro; exact Hw.1

/-- The apply thread carries this resource across Commit. It excludes
a full backend share and permits Snapshot with three quarters. A live
timer supplies an observer here. The default caller owns the quarter. -/
structure SnapshotRow [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions] where
  own : mvcc.api.MvccName → mvcc.KBReal → IProp GF
  be : Loc → apply.AEnv GF → GName → IProp GF
  /-- The caller keeps this resource across every ordinary job. The physical
  row carries the second lend quarter here until a backend swap. -/
  carry : GName → IProp GF
  view : ∀ s E lw, be s E lw ⊣⊢ srvBeOwnLent s E lw ∗ carry lw ∗ ∃ d : mvcc.KBReal,
    ⌜E.BkTie = srvBkTie d⌝ ∗ inv shareN (srvShare E.γ d E.γl) ∗ own E.γ d
  excl : ∀ γ d P (E : CoPset), ↑mvcc.api.mvccN ⊆ E →
    own γ d ∗ mvcc.api.mvccBackend (GF := GF) γ 1 (mvcc.api.etcdStorage d) P ={E}=∗ False
  image : ∀ [ThreadBoundLe GF (2 ^ 29)] kv γ d P,
    srvApi.snapshotWith (GF := GF) kv γ d P
      iprop(own γ d ∗ mvcc.api.mvccBackend γ srvWindowShare (mvcc.api.etcdStorage d) P)

/-- Without a timer observer, join the row's quarter just before the
ordinary snapshot and split it off again on return. -/
abbrev SnapshotRow.physical [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hPers : mvcc.api.persistent.law (GF := GF))
    (hImg : mvcc.api.mvccImage_snapshot.law (GF := GF) (hG := hG))
    (hj : mvcc.api.mvccBackend_join.law (GF := GF)) (hx : mvcc.api.mvccBackend_excl.law (GF := GF))
    (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG)) :
    SnapshotRow (GF := GF) where
  own := srvShareQ
  be := srvBeOwn
  carry := fun lw => lendRead lw false
  view := by
    intro s E lw
    constructor
    · iintro H
      icases srvBeOwn_share s E $$ H with ⟨Hbo, Hown⟩
      icases (srvBeOwnLentFull_split s E lw).1 $$ Hbo with ⟨Hbo, Hcarry⟩
      iframe Hbo Hcarry Hown
    iintro ⟨Hbo, Hcarry, %d, %hd, -, HrQ⟩
    ihave Hbo := (srvBeOwnLentFull_split s E lw).2 $$ [$Hbo $Hcarry]
    iunfold srvBeOwnLentFull at Hbo
    icases Hbo with ⟨%b, %hb, Hbe, Hg, Hro, Hpl, Hrt, Hlv, Hsh, Hlh, Hub⟩
    have hbd : b = d := srvBkTie_inj b d (hb.symm.trans hd)
    subst b
    iunfold srvBeOwn; iexists d
    iframe Hbe Hg Hro Hpl Hrt Hlv Hsh HrQ Hlh Hub
    ipureintro; exact hd
  excl := by
    intro γ d P E _
    iintro ⟨Hq, HB⟩
    iunfold srvShareQ at Hq
    icases Hq with ⟨%P', Hq⟩
    imod hx γ (1 : Qp).half.half (mvcc.api.etcdStorage d) (mvcc.api.etcdStorage d) P P'
      $$ [HB Hq] with HF
    · iframe HB; inext; iexact Hq
    iexfalso; iexact HF
  image := by
    intro _ kv γ d P qo R Q Φ
    iintro %Ψ ⟨#Hpkg, Hm, ⟨Hq, HB⟩, Ho, Hwb, Htok, Hrd, HR, #HQ, HAU⟩ HΨ
    iunfold srvShareQ at Hq
    icases Hq with ⟨%P', Hq⟩
    imod hj γ srvWindowShare (1 : Qp).half.half (mvcc.api.etcdStorage d) P P'
      $$ [HB Hq] with HB
    · iframe HB; inext; iexact Hq
    isimp only [srvWindowShare_add] at HB
    iapply hImg hSnap kv γ d P qo R Q Φ $$ [Hm HB Ho Hwb Htok Hrd HR HAU]
    · iframe Hpkg Hm HB Ho Hwb Htok Hrd HR HQ HAU
    iintro !> %sp %D ⟨Hsn, Ho, Hrd, HR, HB, HQD, Hwf, Himg⟩
    ihave HB : mvcc.api.mvccBackend γ (srvWindowShare + (1 : Qp).half.half)
        (mvcc.api.etcdStorage d) P $$ [HB]
    · rw [srvWindowShare_add]; iexact HB
    icases ((hPers.2.2.2.2.2.2.2.2.2 γ (mvcc.api.etcdStorage d) P).fractional
      srvWindowShare (1 : Qp).half.half).1 $$ HB with ⟨HB, Hq⟩
    iapply HΨ; iframe Hsn Ho Hrd HR HB HQD Hwf Himg
    iunfold srvShareQ; iexists P; iexact Hq

/-- I-L. (D1b, 2026-12-14, codex-1 #92 7701216670; ledger) **The send window's freeze law at the batch lock's data
family `TMs`**: `commitReq_freezeAt`'s statement with the server's lock at `TMs γA.ph γ P True True` in place of
`metaTMR cl γA.ph γ P` (default `tmFreezeLaw_default`; the saved instance, `rtMeta cl tag`, agy-1's). -/
def tmFreezeLaw (cl : Cluster) (TMs : TMFam GF) (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    -- (ledger "Amendment D1 held family") the held lock's family (default the lock's)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) : Prop :=
  storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG) →
  consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG) →
  backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG) →
  backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG) →
  schema.bucket.ID.spec (GF := GF) (hG := hG) →
  schema.bucket.Name.spec (GF := GF) (hG := hG) →
  schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG) →
  ∀ (Rw : TRow GF) (γA : ApplyNames) (ci : Loc) (γ : backend.BNames) (P : backend.BParams) (W : IProp GF)
    (b bh lgh : Loc), ciKeys P →
    P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true →
    storage.hooksParams P → ∀ (s : ApplyState), s.pending = false →
  ∀ (Lk : TLink GF) (Pr : GMap GoString backend.BktData → IProp GF) (Hk : backend.Data → IProp GF)
    (qo : Option Qp),
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty,
          #ci⟩ lgh ∗
      backend.hooksAt b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (TMs γA.ph γ P iprop(True) (fun _ => iprop(True))))
        (batchLockInv γA (TMh γA γA.ph γ P iprop(True) (fun _ => iprop(True)))) iprop(True) b Pr Hk ∗
      srvFreezeCert γA P Pr Hk ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReq γ P (batchLockInv γA (TMs γA.ph γ P iprop(True) (fun _ => iprop(True))))
        (batchLockInv γA (TMh γA γA.ph γ P iprop(True) (fun _ => iprop(True))))
        iprop(True) b (applyThreadOpt γA qo s) (freezeYOpt γA qo s) Pr Hk

theorem tmFreezeLaw_default (cl : Cluster) (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt, CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt) :
    tmFreezeLaw (GF := GF) (hG := hG) cl (@metaTMR _ _ _ _ _ cl) CIP :=
  fun hOn hSave hPut hUR hID hName hSafe Rw γA ci γ P W b bh lgh hP _hc hH s hps Lk Pr Hk qo =>
    commitReq_freezeAt (Rw := Rw) hOn hSave hPut hUR hID hName hSafe cl γA ci γ P W b bh lgh hP hH s hps Lk Pr Hk qo
      CIP hCP

/-- I-L. (D1b) **The commit's relational freeze law at `TMs`** (`snapshot`'s commit): `commitReqD_freezeAt`'s statement
with the lock at `TMs` (default `tmFreezeDLaw_default`; saved: an agreement read returning the unchanged `TM` and
`metaIs`, agy-1's). -/
def tmFreezeDLaw (cl : Cluster) (TMs : TMFam GF) (CIP : GName → GName → w64 → w64 → w64 → IProp GF) : Prop :=
  storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG) →
  consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG) →
  backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG) →
  backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG) →
  schema.bucket.ID.spec (GF := GF) (hG := hG) →
  schema.bucket.Name.spec (GF := GF) (hG := hG) →
  schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG) →
  ∀ (Rw : TRow GF) (γA : ApplyNames) (ci : Loc) (γ : backend.BNames) (P : backend.BParams) (W : IProp GF)
    (b bh lgh : Loc), ciKeys P →
    P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true →
    storage.hooksParams P → ∀ (s : ApplyState), s.pending = false →
  ∀ (Lk : TLink GF) (Pr : GMap GoString backend.BktData → IProp GF) (Hk : backend.Data → IProp GF)
    (qo : Option Qp),
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty,
          #ci⟩ lgh ∗
      backend.hooksAt b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (TMs γA.ph γ P iprop(True) (fun _ => iprop(True))))
        (batchLockInv γA (TMs γA.ph γ P iprop(True) (fun _ => iprop(True)))) iprop(True) b Pr Hk ∗
      srvFreezeCert γA P Pr Hk ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReqD γ P (batchLockInv γA (TMs γA.ph γ P iprop(True) (fun _ => iprop(True))))
        (batchLockInv γA (TMs γA.ph γ P iprop(True) (fun _ => iprop(True))))
        iprop(True) b (applyThreadOpt γA qo s)
        (fun D => iprop(freezeYOpt γA qo s ∗ ⌜∃ t : w64, metaIs D (ciEff γA s.k, t)⌝)) Pr Hk

theorem tmFreezeDLaw_default (cl : Cluster) (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt, CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt) :
    tmFreezeDLaw (GF := GF) (hG := hG) cl (@metaTMR _ _ _ _ _ cl) CIP :=
  fun hOn hSave hPut hUR hID hName hSafe Rw γA ci γ P W b bh lgh hP _hc hH s hps Lk Pr Hk qo =>
    commitReqD_freezeAt (Rw := Rw) hOn hSave hPut hUR hID hName hSafe cl γA ci γ P W b bh lgh hP hH s hps Lk Pr Hk qo
      CIP hCP

/-- I-L. (ledger "Amendment D1 held family, layer 2"; codex-1 #92 7714455571) **`tmFreezeLaw` at a held family `TMh`, given
the window's conversion** (`srvHeldConv`) from the lock to the held lock: what the selected writer proves at its
actual link (codex-1's). Every `tmFreezeLaw` gives it (`tmFreezeLawH_of`). -/
def tmFreezeLawH (cl : Cluster) (TMs : TMFam GF) (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    -- (ledger "Amendment D1 held family") the held lock's family (default the lock's)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) : Prop :=
  storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG) →
  consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG) →
  backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG) →
  backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG) →
  schema.bucket.ID.spec (GF := GF) (hG := hG) →
  schema.bucket.Name.spec (GF := GF) (hG := hG) →
  schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG) →
  ∀ (Rw : TRow GF) (γA : ApplyNames) (ci : Loc) (γ : backend.BNames) (P : backend.BParams) (W : IProp GF)
    (b bh lgh : Loc), ciKeys P →
    P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true →
    storage.hooksParams P → ∀ (s : ApplyState), s.pending = false →
  ∀ (Lk : TLink GF) (Pr : GMap GoString backend.BktData → IProp GF) (Hk : backend.Data → IProp GF)
    (qo : Option Qp),
    srvHeldConv γA (batchLockInv γA (TMs γA.ph γ P iprop(True) (fun _ => iprop(True))))
        (batchLockInv γA (TMh γA γA.ph γ P iprop(True) (fun _ => iprop(True)))) ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty,
          #ci⟩ lgh ∗
      backend.hooksAt b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (TMs γA.ph γ P iprop(True) (fun _ => iprop(True))))
        (batchLockInv γA (TMh γA γA.ph γ P iprop(True) (fun _ => iprop(True)))) iprop(True) b Pr Hk ∗
      srvFreezeCert γA P Pr Hk ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReq γ P (batchLockInv γA (TMs γA.ph γ P iprop(True) (fun _ => iprop(True))))
        (batchLockInv γA (TMh γA γA.ph γ P iprop(True) (fun _ => iprop(True))))
        iprop(True) b (applyThreadOpt γA qo s) (freezeYOpt γA qo s) Pr Hk

/-- I-L. (ledger "Amendment D1 held family, layer 2"; codex-1 #92 7714455571) **`tmFreezeDLaw` at a held family `TMh`, given
the window's conversion** (`srvHeldConv`) from the lock to the held lock: what the selected writer proves at its
actual link (codex-1's). Every `tmFreezeDLaw` gives it (`tmFreezeDLawH_of`). -/
def tmFreezeDLawH (cl : Cluster) (TMs : TMFam GF) (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) : Prop :=
  storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG) →
  consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG) →
  backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG) →
  backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG) →
  schema.bucket.ID.spec (GF := GF) (hG := hG) →
  schema.bucket.Name.spec (GF := GF) (hG := hG) →
  schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG) →
  ∀ (Rw : TRow GF) (γA : ApplyNames) (ci : Loc) (γ : backend.BNames) (P : backend.BParams) (W : IProp GF)
    (b bh lgh : Loc), ciKeys P →
    P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true →
    storage.hooksParams P → ∀ (s : ApplyState), s.pending = false →
  ∀ (Lk : TLink GF) (Pr : GMap GoString backend.BktData → IProp GF) (Hk : backend.Data → IProp GF)
    (qo : Option Qp),
    srvHeldConv γA (batchLockInv γA (TMs γA.ph γ P iprop(True) (fun _ => iprop(True))))
        (batchLockInv γA (TMh γA γA.ph γ P iprop(True) (fun _ => iprop(True)))) ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty,
          #ci⟩ lgh ∗
      backend.hooksAt b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (TMs γA.ph γ P iprop(True) (fun _ => iprop(True))))
        (batchLockInv γA (TMh γA γA.ph γ P iprop(True) (fun _ => iprop(True)))) iprop(True) b Pr Hk ∗
      srvFreezeCert γA P Pr Hk ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReqD γ P (batchLockInv γA (TMs γA.ph γ P iprop(True) (fun _ => iprop(True))))
        (batchLockInv γA (TMh γA γA.ph γ P iprop(True) (fun _ => iprop(True))))
        iprop(True) b (applyThreadOpt γA qo s)
        (fun D => iprop(freezeYOpt γA qo s ∗ ⌜∃ t : w64, metaIs D (ciEff γA s.k, t)⌝)) Pr Hk

theorem tmFreezeLawH_of {cl : Cluster} {TMs : TMFam GF} {CIP : GName → GName → w64 → w64 → w64 → IProp GF}
    {TMh : ApplyNames → TMFam GF} (h : tmFreezeLaw (GF := GF) (hG := hG) cl TMs CIP TMh) :
    tmFreezeLawH (GF := GF) (hG := hG) cl TMs CIP TMh :=
  fun hOn hSave hPut hUR hID hName hSafe Rw γA ci γ P W b bh lgh hP hc hH s hps Lk Pr Hk qo => by
    iintro ⟨-, H⟩
    iapply (h hOn hSave hPut hUR hID hName hSafe Rw γA ci γ P W b bh lgh hP hc hH s hps Lk Pr Hk qo)
    iexact H

theorem tmFreezeDLawH_of {cl : Cluster} {TMs : TMFam GF} {CIP : GName → GName → w64 → w64 → w64 → IProp GF}
    (h : tmFreezeDLaw (GF := GF) (hG := hG) cl TMs CIP) :
    tmFreezeDLawH (GF := GF) (hG := hG) cl TMs CIP :=
  fun hOn hSave hPut hUR hID hName hSafe Rw γA ci γ P W b bh lgh hP hc hH s hps Lk Pr Hk qo => by
    iintro ⟨-, H⟩
    iapply (h hOn hSave hPut hUR hID hName hSafe Rw γA ci γ P W b bh lgh hP hc hH s hps Lk Pr Hk qo)
    iexact H

/-- I-L. (D1b) **The send window's observation law at `TMs`**: `snapObsA`'s statement with the lock at `TMs` (default
`tmObsLaw_default`; saved: through `obs_rtMeta`, agy-1's). -/
def tmObsLaw (cl : Cluster) (TMs : TMFam GF) : Prop :=
  ∀ (γA : ApplyNames) (γ : backend.BNames) (P : backend.BParams), ciKeys P →
  ∀ (s : ApplyState) (tk : w64) (SR : GoString → Prop) (rb : GMap GoString backend.BktData)
    (SA : GoString → Prop) (ra : GMap GoString backend.BktData) (c : w64) (qo : Option Qp),
    ⊢ □ (⌜ciEff γA s.k = W64 0⌝ ∨ srvCIPair (GF := GF) cl (ciEff γA s.k) tk) -∗
      □ (∀ (d : GMap (GoString × GoString) GoString) (r : GMap GoString backend.BktData),
        iprop(freezeYOpt γA qo s ∗ iprop(backend.rbOwnIn γ membership.clusterBkts rb ∗
          backend.rbPart γ SR rb ∗ backend.rbPart γ SA ra) ∗
          -- (2026-12-14, #92 7705547907) the apply thread's `⅜` of the claim (its `claimHalf`)
          dghostVar γA.ph.ck (DFrac.own apply.claimFrac38) c) -∗
          batchLockInv (GF := GF) γA (TMs γA.ph γ P iprop(True) (fun _ => iprop(True))) -∗ backend.hkOwn γ d -∗
          backend.rbOwn γ r -∗
          ⌜ciObsT (ciEff γA s.k) tk d ∧
            (∀ n, (membership.clusterBkts n ∨ SR n) → r.lookup n = rb.lookup n) ∧
            (∀ n, SA n → r.lookup n = ra.lookup n) ∧
            claimNum (d.lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
              go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes)) = c⌝)

theorem tmObsLaw_default (cl : Cluster) : tmObsLaw (GF := GF) cl (@metaTMR _ _ _ _ _ cl) :=
  fun γA γ P hP s tk SR rb SA ra c qo => snapObsA cl γA γ P hP s tk SR rb SA ra c qo

/-- **(S2) The merged snapshot's window** (`createMergedSnapshotMessage`'s premise): with the
apply thread at the applied index `ai`, its consistent index (`loopOk`, `ciEff γ st.k = ai`), its
KV at the log `x.log` (the shared row, `srvApplyKVCore`, in either auth mode), the store invariant,
its tokens (`apply.applyTok`: the thread's and a reader token of the store, the commit's), a time
receipt and a later credit (the snapshot's write-back token), the buckets `SA` lent to it (`bkLendW`:
#7-on, the auth buckets with auth on, none off), the contracts of `s.KV().Commit()`
(`srvKVCommitOk`, over the API's `KV.Commit.contract`) and `s.be.Snapshot()` (`srvBeSnapOk`, over the
row's image proof at the writer's update, `snapImageWith`) with the window's resources
(`RC`, the commit's `RC'` giving the snapshot's `RS`; D22 the stored-index window: `commitReq_freeze`,
`snapObsA`); once the snapshot is taken (`RS'`, its observation `Qd D`, `s.be` back), the apply
thread's resources again, at a state of the same consistent index, with the snapshot's image
`mergedImgM` in the server's auth mode and lease grant at the apply thread's history and compaction
revision, the lent buckets given back (`RA`) and their contents in `D` (`QA`'s). (Strict M1,
2026-11-06: in place of the proof over mvcc's internals, the sole writer's key observation and
SNAPSHOT-SORRY #7-cmp's records; compacting stores covered. R4, 2026-11-07: `lean`'s lending and the
leased rest buckets (`srvRest_open`'s TTLs) ported, the reader token taken; until then the plain
rest image, `mergedImg`, and `threadTok` alone.) -/
theorem mergedCreate_window_replay
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hPers : mvcc.api.persistent.law (GF := GF))
    (hReach : mvcc.api.mvccState_reachable.law (GF := GF))
    (hImg : mvcc.api.mvccImage_snapshot.law (GF := GF) (hG := hG))
    (hj : mvcc.api.mvccBackend_join.law (GF := GF)) (hx : mvcc.api.mvccBackend_excl.law (GF := GF))
    (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (b : GoInterface) (st : ApplyState)
    (ai a t : w64) (A : List EntryModel) (x : apply.ApplyKV) (γw : GName) (γp : WTNames)
    (ua kv : GoInterface)
    (rest : apply.RestM)
    (hbuckets : rest.bk = (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A)).bk)
    (hok : loopOk γ st ai)
    -- (keepfix (c) step 1) the hooks' `srvTermPos` (sub-goal 1's law), and the committed term `tk` at the
    -- consistent index (the image's term row)
    (hTP : srvTermPos_of_cluster.law (GF := GF)) (tk : w64)
    -- (#7-on, `lean`'s) the buckets lent to the window (the auth buckets, with auth on)
    (SA : GoString → Prop) (QA : GMap GoString backend.BktData → Prop) (RA : IProp GF)
    (hSA : ∀ n, SA n → n ∈ restBuckets)
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) (qo : Option Qp := none)
    -- (I-L; option (b), applyAll's callees, 2026-12-14) the server's CI and hook predicates (`isServerM`'s), and the
    -- CI predicate's projection to `srvCIP` (the commit's save, `commitReq_freezeAt`)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)]
    (hCP : ∀ greg gdn k tm rt, CIP greg gdn k tm rt ⊢ srvCIP γr.raft.raft.cl greg gdn k tm rt := by
      intros; iintro H; iexact H)
    -- (D1b) the window's freeze and observation laws at `TMs` and the server's `CIP`
    -- (ledger "Amendment D1 held family, layer 2") at the hook lock's held family, given the window's conversion
    (hFz : tmFreezeLawH (GF := GF) (hG := hG) γr.raft.raft.cl TMs CIP TMh := by
      exact tmFreezeLawH_of (tmFreezeLaw_default _ _ (fun _ _ _ _ _ => by iintro H; iexact H)))
    (hOb : tmObsLaw (GF := GF) γr.raft.raft.cl TMs := by exact tmObsLaw_default _)
    (row : SnapshotRow (GF := GF) := SnapshotRow.physical hPers hImg hj hx hSnap)
    (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerM s γ ci TM E ρ γr (Lk := Lk) (PrW := PrW) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ∗ srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E.γ ∗
      srvWTPool E γp ∗ ⧗ 1 ∗ £ 1 ∗ apply.applyTok E ∗
      applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciApplying ci a t ∗ srvApplyKVCore s E γw γA lw x ua (row.be s E lw) Ch ∗
      srvRestRpM E γr A rest ∗ bkLendW E SA QA RA ∗
      □ (⌜ciEff γ st.k = W64 0⌝ ∨ srvCIPair γr.raft.raft.cl (ciEff γ st.k) tk) ⊢
    |={⊤}=> ∃ (be : GoInterface) (dq : DFrac) (RC RC' RS RS' : IProp GF)
        (Qd : backend.Data → IProp GF),
      srvKVCommitOk kv RC RC' ∗ RC ∗ srvBeAddr s ↦{dq} be ∗
      srvBeSnapOk be RS RS' (fun D => iprop(Qd D ∗
        ⌜∃ term : w64, metaIs D (ciEff γ st.k, term)⌝)) ∗ (RC' -∗ RS) ∗
      (∀ D : backend.Data, RS' -∗ Qd D -∗ srvBeAddr s ↦{dq} be ={⊤}=∗ ∃ st' : ApplyState,
        apply.applyTok E ∗ applyThreadOpt γ qo st' ∗ applyBackend γ ci b ∗ ciApplying ci a t ∗
        srvApplyKVCore s E γw γA lw x ua (row.be s E lw) Ch ∗ srvRestRpM E γr A rest ∗
        mergedImgM E.authMode E.lg γr (ciEff γ st.k) A x.log x.crev D ∗
        RA ∗ ⌜(∃ r, QA r ∧ ∀ n, SA n → D.lookup n = r.lookup n) ∧
          loopOk γ st' ai ∧ ciEff γ st'.k = ciEff γ st.k ∧
          -- (AR-9, 2026-12-02) the state unchanged, so its load supply too
          st' = st⌝) := by
  haveI := srvApi.kvStoreInvG_persistent hPers E.kv E.γ E.Nx E.Cp E.γs
  iintro ⟨#Hpkg, #Hsrv, #Hkva, #Hkv, #Hpool, Hr1, Hl1, Htk, Hst, Hab, Hca, HKV, HRs, HL, #Hpair⟩
  ihave #Htp := isServerM_termPos hTP s γ ci TM E ρ γr Lk PrW (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) $$ Hsrv
  -- (#90 pg64) the server's minimum lease TTL its KV names' (the image's records at `γr.kv.lt.mt`)
  ihave %hmtE := isServerM_mt s γ ci TM E ρ γr Lk PrW (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) $$ Hsrv
  iunfold apply.applyTok at Htk
  irename Htk => Hmr
  ihave ⟨#Hks, %Hwit⟩ := isServerM_kvStoreInv s γ ci TM E ρ γr Lk PrW (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) $$ Hsrv
  obtain ⟨hw1, hw2, hw3, hw4⟩ := Hwit
  -- the server's backend, its hooks and the protocol (`srvBeHooked`, `srvEnvOk`, `isServerCI`)
  iunfold isServerM at Hsrv
  icases Hsrv with ⟨-, #HCI, -, ⟨%v, #Hf⟩, -, -, -, %Htb, -⟩
  -- (2026-11-06, `notes/begin-tok-plan.md`) `backend.Snapshot`'s instance, from the server's bound
  haveI : ThreadBoundLe GF (2 ^ 29) := ⟨by unfold backend.rdPoolN at Htb; omega⟩
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, %Henv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hbh, -⟩
  iunfold srvBeHooked at Hbh
  icases Hbh with ⟨%B, %bh, %lgh, %gx, %Hd, -, #Hbhk, #HhkAt, #HB, -⟩
  obtain ⟨hBT, hcK, hhP, hPk, -, -, hγck, -⟩ := Hd
  obtain ⟨-, -, -, γB, H, hRO, -, B', al, stl, lp, hBT', hγB, -⟩ := Henv
  have hBB' : B' = B := srvBkTie_inj B' B (hBT'.symm.trans hBT)
  subst B γB
  iunfold isServerCI at HCI
  icases HCI with ⟨-, #Hci, #Hinv, -⟩
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hcipkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  ihave #Hmpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  iunfold srvHookLock at HB
  icases HB with ⟨%Hk, #HB, #Hcap, #Hcv⟩
  -- the commit's request: the window opened (`commitReq_freeze`)
  ihave #Hreq := hFz hOn hSave hPut hUR hID hName hSafe TRow.triv γ ci B'.γB B'.P
    (mvcc.api.mvccW gx) B'.be bh lgh hcK (KBReal_claimHk B') hhP st hok.1 Lk PrW Hk qo
    $$ [Hspkg Hbpkg Hschpkg Hcipkg Hbhk HhkAt HB Hcap Hcv Hci Htp Hinv]
  · iframe #
  -- the apply thread's KV resources
  iunfold srvApplyKVCore at HKV
  icases HKV with ⟨Hua, #Hap, Hakv, Hbo, Hra, Hw⟩
  icases srvApplyKVW_open E ua x $$ Hakv with ⟨%p, %c, %Hp, Hub, Hws, Hkb, Hcmo, Hakv⟩
  iunfold apply.kvBk at Hkb
  icases Hkb with ⟨%B2, HmB, Htk, #Hhi, HtB⟩
  ihave %HB2 : ⌜B2 = B'⌝ $$ [HtB]
  · rw [hBT]; iunfold srvBkTie at HtB; iexact HtB
  subst B2
  iunfold apply.cmpOwn at Hcmo
  icases Hcmo with ⟨Hop, Hcr⟩
  icases apply.cmpRight_agree Ch.loan E x.log c x.crev
    $$ [$Hws $Hcr] with ⟨%hc, Hws, Hcr⟩
  subst hc
  icases (row.view s E lw).1 $$ Hbo with ⟨Hbo, Hcarry, %br, %hbr, -, HrQ⟩
  iunfold srvBeOwnLent at Hbo
  icases Hbo with ⟨%d, %hd, Hbe, Hg, #HbRO, HbPl, Hrt, Hlv, #Hsh, HlhB, HubB⟩
  have hdr : d = br := srvBkTie_inj d br (hd.symm.trans hbr)
  subst br
  have hdB : d = B' := srvBkTie_inj d B' (hd.symm.trans hBT)
  subst B'
  -- The row stays with the caller across Commit. Only the server quarter is lent.
  imod srvShare_lendThree hj E.γ d E.γl (E.Pk d) $$ Hsh HmB Htk with HmB
  iunfold apply.bkRT at Hrt
  icases Hrt with ⟨Hrdt, Hopn⟩
  -- the lent buckets (#7-on: the auth buckets, with auth on)
  iunfold bkLendW at HL
  imod HL $$ %d %hBT with ⟨%RL, Hpa, #Hlaw, Hlb⟩
  -- the snapshot's write-back token
  imod srvWTPool_take_extra_d E γp d _ $$ Hpool Hr1 Hl1 Hg with ⟨Ht1, Hg⟩
  -- the rest buckets, at the image of the applied log's leases (lease-expiry)
  iunfold srvRestRpM at HRs
  icases HRs with ⟨HRs, Hclh, Htag⟩
  -- (claim tie step 4, A3) the apply thread's half of the backend's claim ghost, lent to the observation
  ihave Hclh := (apply.claimHalf_split _ _).1 $$ Hclh
  icases Hclh with ⟨Hcl1, Hck, Hokf⟩
  ihave Hck : dghostVar (GF := GF) γ.ph.ck (DFrac.own apply.claimFrac38) (srvClaimM γr A) $$ [Hck]
  · rw [← hγck]; iexact Hck
  ihave ⟨%f, %Hfb, HRs, HLt, #HGI, #HRq, HEv⟩ := srvRestRpMB_open E γr A rest $$ HRs
  obtain ⟨secured, hRO, -⟩ := hRO
  rw [hRO]
  iunfold srvRestOwnAtH at HRs
  icases HRs with ⟨Hro, HH⟩
  iunfold srvRestOwnAt at Hro
  icases Hro with ⟨Hrc, Hrn, Hcl, %Hmi⟩
  have hbk := restLeasesWith_bk_congr f (srvIds E (appliedTableM γr A).ids) _ _ hbuckets
  ihave Hrb : iprop(backend.rbOwnIn (GF := GF) d.γB membership.clusterBkts
      (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
        (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A))).bk ∗
    srvRestPart secured E.authMode d.γB
      (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
        (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A))).bk ∗
    RL) $$ [Hrc Hrn Hpa]
  · rw [← hbk]; iframe Hrc Hrn Hpa
  have hRB : ∀ n ∈ restBuckets, d.P.RB n = true := fun n hn => by
    simp [mvcc.KBReal.P, hn]
  have hPkd : E.Pk d = batchLockInv γ (TMs γ.ph d.γB d.P iprop(True) (fun _ => iprop(True))) := hPk
  imodintro
  iexists srvBeIface d.be, DFrac.own (1 : Qp).half
  iexists iprop(mvcc.api.mvccReaders E.γ 1 ∗
      mvcc.api.mvccBackend E.γ srvWindowShare (mvcc.api.etcdStorage d) (E.Pk d) ∗ applyThreadOpt γ qo st ∗
      mvcc.api.storageReq (mvcc.api.etcdStorage d) (E.Pk d) (applyThreadOpt γ qo st) (freezeYOpt γ qo st) ∗ row.own E.γ d)
  iexists iprop(mvcc.api.mvccReaders E.γ 1 ∗
      mvcc.api.mvccBackend E.γ srvWindowShare (mvcc.api.etcdStorage d) (E.Pk d) ∗ freezeYOpt γ qo st ∗ row.own E.γ d)
  iexists iprop(mvcc.api.mvccReaders E.γ 1 ∗
      ((row.own E.γ d ∗ mvcc.api.mvccBackend E.γ srvWindowShare (mvcc.api.etcdStorage d) (E.Pk d)) ∗
      backend.bOpen d.γB backend.rdOpen ∗ backend.wbTok d.γB ∗ backend.rdTok d.γB d.P d.be ∗
      (freezeYOpt γ qo st ∗ iprop(backend.rbOwnIn d.γB membership.clusterBkts
          (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
            (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A))).bk ∗
        srvRestPart secured E.authMode d.γB
          (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
            (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A))).bk ∗
        RL) ∗ dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (srvClaimM γr A)) ∗
      srvApi.wStQ E.γs E.stq x.log x.crev))
  iexists iprop(mvcc.api.mvccReaders E.γ 1 ∗ (backend.bOpen d.γB backend.rdOpen ∗
      backend.rdTok d.γB d.P d.be ∗ (freezeYOpt γ qo st ∗ iprop(backend.rbOwnIn d.γB membership.clusterBkts
          (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
            (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A))).bk ∗
        srvRestPart secured E.authMode d.γB
          (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
            (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A))).bk ∗
        RL) ∗ dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (srvClaimM γr A)) ∗
      (row.own E.γ d ∗ mvcc.api.mvccBackend E.γ srvWindowShare (mvcc.api.etcdStorage d) (E.Pk d))))
  iexists (fun D : backend.Data =>
    iprop(srvApi.wStQ (GF := GF) E.γs E.stq x.log x.crev ∗
      mergedImgM E.authMode E.lg γr (ciEff γ st.k) A x.log x.crev D ∗
      ⌜∃ ra, QA ra ∧ ∀ n, SA n → D.lookup n = ra.lookup n⌝))
  isplitr
  · iapply srvKVCommitOk_of_kv hsh kv E.γ srvWindowShare (mvcc.api.etcdStorage d) (E.Pk d)
      (applyThreadOpt γ qo st) (freezeYOpt γ qo st) (row.own E.γ d)
    iframe #
  isplitl [Hmr HmB Hst HrQ]
  · iframe Hmr HmB Hst
    rw [hPkd]
    -- (D11 (b) layer 2) the request at the server's backend (`srvBeHooked`'s, at its hooks' held resources)
    isplitl []
    · iapply mvcc.api.storageReq_of_commitReq
      iframe HB Hreq
    iexact HrQ
  isplitl [Hbe]
  · iexact Hbe
  isplitr
  · -- the snapshot in the window, at the writer's update (`snapImageWith`)
    iunfold srvBeSnapOk
    iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty, #d.be⟩
    isplitr
    · ipureintro; rfl
    iintro %Φ !> ⟨⟨Hmr, HmB, Ho, Hwb, Hrd, HR, Hws⟩, Htok⟩ HΦ
    wp_apply (srvApi.snapImageWith hPers hReach
        iprop(row.own E.γ d ∗ mvcc.api.mvccBackend E.γ srvWindowShare (mvcc.api.etcdStorage d) (E.Pk d))
        E.Nx E.Cp E.kv E.γ E.γs x.log x.crev d (E.Pk d)
        (row.image E.kv E.γ d (E.Pk d))
        backend.rdOpen
        iprop(freezeYOpt γ qo st ∗ iprop(backend.rbOwnIn d.γB membership.clusterBkts
            (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
              (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A))).bk ∗
          srvRestPart secured E.authMode d.γB
            (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
              (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A))).bk ∗
          RL) ∗ dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (srvClaimM γr A))
        (fun dd r => ciObsT (ciEff γ st.k) tk dd ∧
          (∀ n, (membership.clusterBkts n ∨ restSet E.authMode n) → r.lookup n =
            (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
              (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A))).bk.lookup n) ∧
          (∃ ra, QA ra ∧ ∀ n, SA n → r.lookup n = ra.lookup n) ∧
          claimNum (dd.lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
            go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes)) = srvClaimM γr A))
      $$ [HmB Ho Hwb Htok Hrd HR Hws]
      as %sp %D ⟨Hsn, Ho, Hrd, HR, HmB, Hws, %HQD, Hwf, %Hre, %u, #Him⟩
    · iframe #; iframe HmB Ho Hwb Htok Hrd HR Hws
      rw [hPkd]
      iintro !> %dd %r ⟨HY, ⟨Hrc, Hrn, HRL⟩, Hck⟩ HPk Hhk Hrb'
      icases Hlaw $$ %r HRL Hrb' with ⟨%Hra, -, Hrb'⟩
      ihave Hnone := backend.rbPart_none (GF := GF) d.γB ∅
      -- Read the full rest image using either client. The observation
      -- law now only needs the cluster part and two empty masks.
      icases srvRestPart_agree secured E.authMode d.γB _ r $$ [$Hrn $Hrb'] with ⟨-, Hrb', %Hrest⟩
      ihave Hrn := backend.rbPart_none (GF := GF) d.γB
        (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
          (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A))).bk
      ihave %Hob := (hOb γ d.γB d.P hcK st tk (fun _ => False)
        (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
          (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A))).bk (fun _ => False) ∅
        (srvClaimM γr A) qo)
        $$ Hpair [HY Hrc Hrn Hnone Hck] HPk Hhk Hrb'
      · iframe HY Hrc Hrn Hnone Hck
      ipureintro
      exact ⟨Hob.1, fun n h => h.elim (fun hc => Hob.2.1 n (Or.inl hc))
        (fun hr => (Hrest n hr).symm), Hra, Hob.2.2.2⟩
    -- (#102 item 11 stage 2) the snapshot's stored storage version is bounded, by the backend's value bit
    ihave #HbitD : backend.hvV (GF := GF) d.γB true $$ []
    · ihave #HbRO' := HbRO
      iunfold srvBeRO at HbRO'
      icases HbRO' with ⟨%_, %_, %_, -, #Hbit, -⟩
      iexact Hbit
    ihave %HsvD := Hwf $$ HbitD
    iapply HΦ
    simp only []
    iframe Hsn Hmr Ho Hrd HR HmB Hws
    obtain ⟨⟨⟨hci1, t1, ht1⟩, htk⟩, hrbD, hraD, hclD⟩ := HQD
    have hclD' : claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = srvClaimM γr A := by
      rw [← claimOfP_KB d D]; exact hclD
    rw [backend.hkData_lookup, ciKeys_hk hcK (Or.inl rfl)] at hci1
    rw [backend.hkData_lookup, ciKeys_hk hcK (Or.inr rfl)] at ht1
    isplitl
    · isplitl
      · iunfold mergedImgM
        isplitr
        · ipureintro
          exact ⟨by simpa using hci1, ⟨t1, by simpa using ht1⟩,
            bkRestAtM_of_obs E γr A d f D hRB hrbD Hfb hmtE, Hre, hclD', svKeyOk_of_hvWfD d HsvD⟩
        isplitr
        · iexists u; iexact Him
        -- (keepfix (c) step 1, G5) the term row: the observed term the caller's committed one
        rcases htk with h0 | htk
        · ileft; ipureintro; exact h0
        rw [backend.hkData_lookup, ciKeys_hk hcK (Or.inr rfl)] at htk
        have hmt : metaTermOf D = tk :=
          metaTermOf_of_metaIs (m := (ciEff γ st.k, tk)) ⟨by simpa using hci1, by simpa using htk⟩
        rw [hmt]
        icases Hpair with (%h0 | #Hp)
        · ileft; ipureintro; exact h0
        · iright; iexact Hp
      ipureintro
      obtain ⟨ra, hQA, hraD⟩ := hraD
      refine ⟨ra, hQA, fun n h => ?_⟩
      have := hraD n h
      simp only [backend.rbData_lookup, hRB n (hSA n h), ↓reduceIte] at this
      exact this
    ipureintro; exact ⟨t1, by simpa using hci1, by simpa using ht1⟩
  isplitl [Hopn Ht1 Hrdt Hrb Hws Hck]
  · iintro ⟨Hmr, HmB, HY, HrQ⟩
    iframe Hmr HrQ HmB Hopn Ht1 Hrdt HY Hrb Hws Hck
  · iintro %D ⟨Hmr, Hopn, Hrdt, ⟨HY, Hrb, Hck⟩, ⟨HrQ, HmB⟩⟩ ⟨Hws, #Hmi, %Hra'⟩ Hbe
    ihave Hclh : apply.claimHalf (GF := GF) E (srvClaimM γr A) $$ [Hcl1 Hck Hokf]
    · iapply (apply.claimHalf_split _ _).2; iframe Hcl1 Hokf; rw [hγck]; iexact Hck
    -- Return the quarter to the share invariant and recover the lend token.
    imod srvShare_returnThree hPers hj E.γ d E.γl (E.Pk d) (row.own E.γ d)
      (row.excl E.γ d (E.Pk d)) $$ Hsh HrQ HmB with ⟨HmB, HrQ, Htk⟩
    icases Hrb with ⟨Hrc, Hrn, Hpa⟩
    imod Hlb $$ Hpa with HRA
    imod unfreezeOpt (Rw := TRow.triv) γ qo st Lk $$ Hinv HY with Hst
    imodintro
    iexists st
    iframe Hst Hab Hca Hmi
    isplitl [Hmr]
    · iunfold apply.applyTok; iframe Hmr
    isplitl [Hua Hub Hop Hcr Hws Hakv HmB Htk Hrdt Hopn Hra Hw Hbe Hg HbPl Hlv HrQ HlhB HubB Hcarry]
    · iunfold srvApplyKVCore
      isplitl [Hua]
      · iexact Hua
      isplitr
      · iexact Hap
      isplitl [Hub Hop Hcr Hws HmB Htk Hakv]
      · iapply Hakv $$ %x.crev Hub Hws [HmB Htk] [Hop Hcr]
        · iunfold apply.kvBk
          iexists d
          iframe HmB Htk Hhi
          rw [hBT]
          iunfold srvBkTie
          ipureintro; rfl
        iunfold apply.cmpOwn
        iframe Hop
        iexact Hcr
      isplitl [Hbe Hg HbPl Hrdt Hopn Hlv HrQ HlhB HubB Hcarry]
      · iapply (row.view s E lw).2
        isplitr [Hcarry HrQ]
        · iunfold srvBeOwnLent
          iexists d
          iframe Hbe Hg HbRO HbPl Hlv Hsh HlhB HubB
          isplitr; · ipureintro; exact hd
          iunfold apply.bkRT; iframe Hrdt Hopn
        isplitl [Hcarry]; · iexact Hcarry
        iexists d
        iframe Hsh HrQ
        ipureintro; exact hd
      isplitl [Hra]
      · iexact Hra
      iexact Hw
    isplitl [Hrc Hrn Hcl HH HLt HEv Hclh Htag]
    · iunfold srvRestRpM
      iframe Hclh Htag
      iapply srvRestRpMB_close
      iframe HLt HGI HRq HEv
      iexists f
      isplitr
      · ipureintro; exact Hfb
      rw [hRO]
      iunfold srvRestOwnAtH
      iframe HH
      iunfold srvRestOwnAt
      rw [hbk]
      iframe Hrc Hrn Hcl
      ipureintro; simpa only [hbk] using Hmi
    isplitl [HRA]
    · iexact HRA
    ipureintro; exact ⟨Hra', hok, rfl, rfl⟩

/-- The caught-up case uses the applied log's membership image directly. -/
theorem mergedCreate_window
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hPers : mvcc.api.persistent.law (GF := GF))
    (hReach : mvcc.api.mvccState_reachable.law (GF := GF))
    (hImg : mvcc.api.mvccImage_snapshot.law (GF := GF) (hG := hG))
    (hj : mvcc.api.mvccBackend_join.law (GF := GF)) (hx : mvcc.api.mvccBackend_excl.law (GF := GF))
    (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) {k0 : Nat} (b : GoInterface) (st : ApplyState)
    (ai a t : w64) (A : List EntryModel) (x : apply.ApplyKV) (γw : GName) (γp : WTNames)
    (ua kv : GoInterface)
    -- (k0, ledger 2026-12-12) the apply thread's rest buckets the model's (`restModelAt_bk_inv`)
    (hbkAt : (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk =
      (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A)).bk)
    (hok : loopOk γ st ai)
    (hTP : srvTermPos_of_cluster.law (GF := GF)) (tk : w64)
    -- (#7-on, `lean`'s) the buckets lent to the window (the auth buckets, with auth on)
    (SA : GoString → Prop) (QA : GMap GoString backend.BktData → Prop) (RA : IProp GF)
    (hSA : ∀ n, SA n → n ∈ restBuckets)
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) (qo : Option Qp := none)
    -- (I-L; option (b), applyAll's callees, 2026-12-14) the server's CI and hook predicates (`isServerM`'s), and the
    -- CI predicate's projection to `srvCIP` (the commit's save, `commitReq_freezeAt`)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)]
    (hCP : ∀ greg gdn k tm rt, CIP greg gdn k tm rt ⊢ srvCIP γr.raft.raft.cl greg gdn k tm rt := by
      intros; iintro H; iexact H)
    -- (D1b) the window's freeze and observation laws at `TMs` and the server's `CIP`
    -- (ledger "Amendment D1 held family, layer 2") at the hook lock's held family, given the window's conversion
    (hFz : tmFreezeLawH (GF := GF) (hG := hG) γr.raft.raft.cl TMs CIP TMh := by
      exact tmFreezeLawH_of (tmFreezeLaw_default _ _ (fun _ _ _ _ _ => by iintro H; iexact H)))
    (hOb : tmObsLaw (GF := GF) γr.raft.raft.cl TMs := by exact tmObsLaw_default _)
    (row : SnapshotRow (GF := GF) := SnapshotRow.physical hPers hImg hj hx hSnap)
    (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerM s γ ci TM E ρ γr (Lk := Lk) (PrW := PrW) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ∗ srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E.γ ∗
      srvWTPool E γp ∗ ⧗ 1 ∗ £ 1 ∗ apply.applyTok E ∗
      applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciApplying ci a t ∗ srvApplyKVCore s E γw γA lw x ua (row.be s E lw) Ch ∗
      srvRestM E γr k0 A ∗ bkLendW E SA QA RA ∗
      □ (⌜ciEff γ st.k = W64 0⌝ ∨ srvCIPair γr.raft.raft.cl (ciEff γ st.k) tk) ⊢
    |={⊤}=> ∃ (be : GoInterface) (dq : DFrac) (RC RC' RS RS' : IProp GF)
        (Qd : backend.Data → IProp GF),
      srvKVCommitOk kv RC RC' ∗ RC ∗ srvBeAddr s ↦{dq} be ∗
      srvBeSnapOk be RS RS' (fun D => iprop(Qd D ∗
        ⌜∃ term : w64, metaIs D (ciEff γ st.k, term)⌝)) ∗ (RC' -∗ RS) ∗
      (∀ D : backend.Data, RS' -∗ Qd D -∗ srvBeAddr s ↦{dq} be ={⊤}=∗ ∃ st' : ApplyState,
        apply.applyTok E ∗ applyThreadOpt γ qo st' ∗ applyBackend γ ci b ∗ ciApplying ci a t ∗
        srvApplyKVCore s E γw γA lw x ua (row.be s E lw) Ch ∗ srvRestM E γr k0 A ∗
        mergedImgM E.authMode E.lg γr (ciEff γ st.k) A x.log x.crev D ∗
        RA ∗ ⌜(∃ r, QA r ∧ ∀ n, SA n → D.lookup n = r.lookup n) ∧
          loopOk γ st' ai ∧ ciEff γ st'.k = ciEff γ st.k ∧
          -- (AR-9, 2026-12-02) the state unchanged, so its load supply too
          st' = st⌝) := by
  simpa only [srvRestRpM_model] using
    mergedCreate_window_replay hsh hPers hReach hImg hj hx hSnap hOn hSave hPut hUR hID hName hSafe
      s γ ci TM E ρ γr b st ai a t A x γw γp ua kv _ hbkAt hok hTP tk SA QA RA hSA Lk PrW qo CIP HkS TMs TMh hCP hFz hOb row Ch

/-- When the backend is at or below the apply cursor, the sender retains the
caller's configuration, index and term. -/
theorem EtcdServer.createMergedSnapshotMessage.caughtUp_of_spec
    (h : EtcdServer.createMergedSnapshotMessage.spec (GF := GF) (hG := hG)) :
    EtcdServer.createMergedSnapshotMessage.specCaughtUp (GF := GF) (hG := hG) := by
  intro s ml st snapt snapi ci terms boot cs lg kv be dq RC RC' RS RS' Qd γs hci hsz hsh
  iintro %Φ ⟨#Hpkg, #Hlgf, #Hlgn, Hlr, #Hkvf, Hkv, HRC, Hbe, Hsnap, HR, Hm, #Hpb, #Hcs, Htok⟩ HΦ
  have hn : ¬uint.Z snapi < uint.Z ci := by omega
  have hc := h s ml st snapt snapi ci snapt terms boot cs lg kv be dq RC RC' RS RS' Qd γs hsz hsh
  simp only [hn, ↓reduceIte] at hc
  iapply hc $$ %Φ [Hlr Hkv HRC Hbe Hsnap HR Hm Htok]
  · iframe Hpkg Hlgf Hlgn Hlr Hkvf Hkv HRC Hbe HR Hm Hpb Hcs Htok
    iunfold srvBeSnapOk at Hsnap
    iunfold srvBeSnapOk
    icases Hsnap with ⟨%bi, %hb, #Hsnap⟩
    iexists bi
    isplitr; · ipureintro; exact hb
    iintro !> %Ψ Hpre HΨ
    wp_apply Hsnap $$ [Hpre] as %sp %D ⟨Hopen, Hrs, HQ, %hm⟩
    · iexact Hpre
    iapply HΨ $$ %sp %D
    dsimp only
    iframe Hopen Hrs HQ
    obtain ⟨t, ht⟩ := hm
    iexists t
    isplitr; · ipureintro; exact ht
    iintro %hf
    exact hf.elim
  inext
  iintro %mg ⟨Hlr, Hrs, Hbe, Htok, %rc, %D, %c, Hmg, Hm, Hsz, Hcs0, -, %hb, Hr, HQ⟩
  ihave Hopt := Hcs0 $$ %(by trivial)
  iapply HΦ
  iframe Hlr Hrs Hbe Htok
  iexists rc, D, c
  iframe Hmg Hm Hsz Hopt Hr HQ
  ipureintro; exact hb

/-- **The leased rest image of an observed snapshot, auth off** (`merged_image`'s rest part): the
mode-off rest buckets `bkRestAtM .off` of the applied log, at its leases where the cluster grants
them, are its leased image `bkRestAtL` (`imageRestAt`'s), given that a cluster granting none has a
log granting none (`hn`). -/
theorem bkRestAtL_of_M_off {γk : KVNames} {bootLog : List EntryM} {L : List EntryModel}
    {D : backend.Data} (lg : Bool) (hn : lg = false → (kvTableOf γk.c0 γk.ch0 [] (claimMask γk.c0 L)).ids = [])
    (h : bkRestAtM γk.lt.mt .off (if lg then kvTableOf γk.c0 γk.ch0 [] (claimMask γk.c0 L) else []) γk.c0 bootLog L D) :
    bkRestAtL γk bootLog L D := by
  obtain ⟨f, hb, hrest⟩ := h
  have hall : ∀ n ∈ restBuckets, D.lookup n = (apply.restLeasesWith f
      (LeaseTable.ids (if lg then kvTableOf γk.c0 γk.ch0 [] (claimMask γk.c0 L) else [])) (restModel γk.c0 bootLog L)).bk.lookup n :=
    fun n hn' => hrest n hn' (Classical.em _ |>.elim Or.inl (fun h => Or.inr h))
  cases lg
  · have he : LeaseTable.ids ([] : LeaseTable) = [] := rfl
    simp only [Bool.false_eq_true, ↓reduceIte, he, apply.restLeasesWith_nil] at hall
    exact bkRestAtL_of_nil (hn rfl) hall
  · simp only [↓reduceIte] at hall hb
    exact ⟨f, hb, hall⟩

end proof

end EtcdGrove
end Perennial

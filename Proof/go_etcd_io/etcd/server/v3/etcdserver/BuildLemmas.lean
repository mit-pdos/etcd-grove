/-
**What `NewServer`'s proof uses of the server's results, from the callees' specs** (unit N4,
2026-10-17: the import cycle broken). `etcdserver/Results.lean` imports the server's `Link.lean`,
which imports `NewServer`'s proof; so the bridges `NewServer` needs -- the backend over the
server's hooks (`backend_server_hooks`) and the server's KV from `mvcc.New`
(`server_kv_watchable`) -- are stated here with the specs they use as hypotheses, and
`Results.lean` instantiates them with the linked results. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.New
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InstanceLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex


section backend
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
/- (T10 session 10) Generic over the apply protocol's image row `Rw` (`consInv γA Rw`). -/
variable {Rw : TRow GF}

/-- The real backend's facts of the instance `d` are those of `d` not compacting (question 5's core
stage, part (1): the server's store at `{ d with cm := false }`). -/
theorem isBackend_cmOff (d : mvcc.KBReal) (Pk : IProp GF) :
    backend.isBackend (GF := GF) d.γB d.P (mvcc.lateW d.gx) Pk d.be ⊢
      backend.isBackend ({ d with cm := false } : mvcc.KBReal).γB ({ d with cm := false } : mvcc.KBReal).P (mvcc.lateW ({ d with cm := false } : mvcc.KBReal).gx) Pk ({ d with cm := false } : mvcc.KBReal).be := by
  exact .rfl

theorem plHookRO_cmOff (d : mvcc.KBReal) (f : GoFunc) :
    backend.plHookRO (GF := GF) d.γB f ⊢ backend.plHookRO ({ d with cm := false } : mvcc.KBReal).γB f := by
  exact .rfl

theorem keySized_cmOff (d : mvcc.KBReal) :
    (□ ∀ (γB : backend.BNames) (b : Loc), mvcc.keySized (GF := GF) γB d.P b) ⊢
      □ ∀ (γB : backend.BNames) (b : Loc),
        mvcc.keySized γB ({ d with cm := false } : mvcc.KBReal).P b := by
  exact .rfl

/-- The same facts at the instance in either mode (`{ d with cm := c }`: M2's server). -/
theorem isBackend_withCm (d : mvcc.KBReal) (c : Bool) (Pk : IProp GF) :
    backend.isBackend (GF := GF) d.γB d.P (mvcc.lateW d.gx) Pk d.be ⊢
      backend.isBackend ({ d with cm := c } : mvcc.KBReal).γB ({ d with cm := c } : mvcc.KBReal).P
        (mvcc.lateW ({ d with cm := c } : mvcc.KBReal).gx) Pk ({ d with cm := c } : mvcc.KBReal).be := by
  exact .rfl

/-- **`NewServer`'s backend's stop channels are the server's** (`bootstrap`'s lock resource),
at the instance in either compaction mode. (The `lean` merge, 2026-11-06: at the store's write
invariant of mvcc's API, `mvcc.api.mvccW d.gx`, in place of `lean`'s `lateWB`/`lateWD_boot`.) -/
theorem srvStopChans_boot (cl : Cluster) (γA : ApplyNames) (d : mvcc.KBReal) (c : Bool) :
    backend.isBackendS (GF := GF) d.γB d.P (mvcc.api.mvccW d.gx)
        (batchLockInv γA (metaTMR cl γA.ph d.γB d.P)) (batchLockInv γA (metaTMR cl γA.ph d.γB d.P)) iprop(True) d.be ∗
      backend.isStopChans d.γB d.P (mvcc.api.mvccW d.gx)
        (batchLockInv γA (metaTMR cl γA.ph d.γB d.P)) d.be ⊢
      srvStopChans cl γA ({ d with cm := c } : mvcc.KBReal) := by
  unfold srvStopChans
  exact .rfl

theorem plHookRO_withCm (d : mvcc.KBReal) (c : Bool) (f : GoFunc) :
    backend.plHookRO (GF := GF) d.γB f ⊢ backend.plHookRO ({ d with cm := c } : mvcc.KBReal).γB f := by
  exact .rfl

theorem keySized_withCm (d : mvcc.KBReal) (c : Bool) :
    (□ ∀ (γB : backend.BNames) (b : Loc), mvcc.keySized (GF := GF) γB d.P b) ⊢
      □ ∀ (γB : backend.BNames) (b : Loc),
        mvcc.keySized γB ({ d with cm := c } : mvcc.KBReal).P b := by
  exact .rfl

-- (Strict M1, 2026-11-06) `server_kv_watchable_of` and `server_kv_watchable_ofM` deleted: they
-- bridged `NewServer` to mvcc's internal `mvcc.New.spec` (the sole writer `txn.kvWriter`,
-- `txn.storeWTs`, `mvcc.isWatchableStore`, the watch tokens and readers, the mode tag). Over the API
-- the boot calls `mvcc.api.New.spec` (over `mvccStorageFor`, from `etcdStorage_open.law`) directly.

/-- `backend_server_hooks` (`Results.lean`) from the specs it uses. -/
theorem backend_server_hooks_of
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (cl : Cluster) (γA : ApplyNames) (ci : Loc) (γ : backend.BNames)
    (P : backend.BParams) (W : IProp GF) (b bh lgh : Loc) (hP : ciKeys P)
    (hH : storage.hooksParams P) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty,
          #ci⟩ lgh ∗
      backend.isBackendNH γ P W (batchLockInv γA (metaTMR cl γA.ph γ P)) b (storage.hooksIface bh) ∗
      isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw) ∗ regdOrLink γA γ ⊢
      backend.isBackend γ P W (batchLockInv γA (metaTMR cl γA.ph γ P)) b := by
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hnh, #Hci, #Htp, #Hinv, #Hrl⟩
  iapply isBackend_backendHooks hOn γ P W
    (batchLockInv γA (metaTMR cl γA.ph γ P)) b bh _ lgh hH
  iframe Hspkg Hbpkg Hsch Hh Hnh
  iintro !> #Hb %t #Ht
  iapply ci_saveSpec (Rw := Rw) cl hSave hPut hUR hID hName hSafe γA ci γ P W _ b t hP hH
  iframe #

/-- **The physical names of the backend `applySnapshot` opens** (D22 receiver epochs, S8b,
2026-10-24): the fresh `π0` with the new backend's write-back and open names. -/
abbrev futPhys (π0 : ApplyPhys) (γB : backend.BNames) : ApplyPhys :=
  { π0 with bwb := γB.wb, bopn := γB.opn, bcls := γB.cls, hkc := γB.hkc, bn := γB }

/-- **The server's hooks' contract for the backend `applySnapshot` opens** (D22 receiver epochs,
S8b, 2026-10-24; `OpenSnapshotBackend`'s `openPre`): for the family of batch-lock resources
`batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB P)` (the protocol at the fresh names `π0`
carrying the new backend's write-back and open names, so a hook of the backend before its names are
registered finds the payment rights deposited for it: `regdOrLink`'s second case). -/
theorem hooksOk_server_fut
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : backend.BParams)
    (W : backend.BNames → IProp GF) (bh lgh : Loc) (hP : ciKeys P) (hH : storage.hooksParams P)
    (Lk : TLink GF := TLink.triv) (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    -- (d6 4a′) the caller's index-indexed row and its mover (`ci_saveSpec`'s `Q`, `hQ`)
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (hQ : ∀ γB : backend.BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) := by
      exact fun _ => metaTMR_Q_true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty,
          #ci⟩ lgh ∗
      isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.hooksOk P W
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (storage.hooksIface bh) := by
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hci, #Htp, #Hinv⟩
  iapply hooksOk_backendHooks hOn P W _ bh _ lgh hH
  iframe Hspkg Hbpkg Hsch Hh
  iintro !> %γ %b %t Hb #Ht
  inext
  ihave #Hrl : regdOrLink (γA.withPh (futPhys π0 γ)) γ $$ []
  · iunfold regdOrLink; iright; ipureintro; exact ⟨rfl, rfl⟩
  iapply ci_saveSpec (Rw := Rw) cl hSave hPut hUR hID hName hSafe (γA.withPh (futPhys π0 γ)) ci γ P (W γ) _ b
    t hP hH Lk (Ir γ) (Q γ) (hQ γ)
  ihave #Hinv' : inv applyN (consInv (γA.withPh (futPhys π0 γ)) Rw Lk) $$ []
  · rw [show consInv (GF := GF) (γA.withPh (futPhys π0 γ)) Rw Lk = consInv γA Rw Lk from rfl]; iexact Hinv
  iframe Hbpkg Hsch Hcpkg Hb Ht Hci Htp Hinv' Hrl

/-- (backend-il items (i)+(ii), ledger 2026-12-12 "the backend opener at a caller's `Pr` and `Hk`"; I-B, I-L) **The
server's hooks' contract for the backend `applySnapshot` opens, at the lock's `Pr` and the hooks' certificate `Hk`**:
`hooksOk_server_fut` with the indexer's save lent the lock's `Pr γB` and certifying `Hs γB` from the commit's
certificate `Hc γB` (or the generation retired, `ci_saveSpecC`'s `hHk`), and `Hs` at the save's data giving `Hk` at the
data the hook leaves (`hHk`, over `hookLastStep`); the lock's certificate wands `lkCertW` at every backend's names. -/
theorem hooksOk_server_futR
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : backend.BParams)
    (W : backend.BNames → IProp GF) (bh lgh : Loc) (hP : ciKeys P) (hH : storage.hooksParams P)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF)
    (Hc : backend.BNames → GMap GoString backend.BktData → w64 → IProp GF)
    (Hs Hk : backend.BNames → backend.Data → IProp GF)
    (hHs : ∀ (γB : backend.BNames) (S : backend.Data) (m : MetaCI), metaIs S m →
      (iprop(□ (Hc γB (backend.rbData P S) m.1 ∨ applyRetired (γA.withPh (futPhys π0 γB)))) : IProp GF) ⊢ □ Hs γB S)
    (hHk : ∀ (γB : backend.BNames) (st1 st' : backend.BSess), hookLastStep st1 st' →
      (iprop(□ Hs γB st1.S) : IProp GF) ⊢ □ Hk γB st'.S)
    (Lk : TLink GF := TLink.triv) (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (hQ : ∀ γB : backend.BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) := by
      exact fun _ => metaTMR_Q_true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty,
          #ci⟩ lgh ∗
      isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      □ (∀ γB : backend.BNames, lkCertW (γA.withPh (futPhys π0 γB)) Lk (Pr γB) (Hc γB)) ⊢
      backend.hooksOk P W
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (storage.hooksIface bh) Pr Hk := by
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hci, #Htp, #Hinv, #Hlc⟩
  iapply hooksOk_backendHooksR hOn P W _ bh _ lgh hH Pr Hs Hk hHk
  iframe Hspkg Hbpkg Hsch Hh
  iintro !> %γ %b %t Hb #Ht
  inext
  ihave #Hrl : regdOrLink (γA.withPh (futPhys π0 γ)) γ $$ []
  · iunfold regdOrLink; iright; ipureintro; exact ⟨rfl, rfl⟩
  iapply ci_saveSpecC (Rw := Rw) cl hSave hPut hUR hID hName hSafe (γA.withPh (futPhys π0 γ)) ci γ P (W γ) _ b
    t hP hH Lk (Ir γ) (Q γ) (hQ γ) (Pr γ) (Hc γ) (Hs γ) (hHs γ) (Pr γ)
  ihave #Hinv' : inv applyN (consInv (γA.withPh (futPhys π0 γ)) Rw Lk) $$ []
  · rw [show consInv (GF := GF) (γA.withPh (futPhys π0 γ)) Rw Lk = consInv γA Rw Lk from rfl]; iexact Hinv
  ihave #Hlcγ := Hlc $$ %γ
  iframe Hbpkg Hsch Hcpkg Hb Ht Hci Htp Hinv' Hrl Hlcγ

end backend

end EtcdGrove
end Perennial

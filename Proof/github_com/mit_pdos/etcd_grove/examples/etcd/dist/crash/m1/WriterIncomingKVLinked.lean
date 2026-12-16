/- The KV restore path consumes the old mirror's loan. The restored mirror
is published to the timer until the apply thread relinks. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingRestoreLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WinTieLink
@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The apply thread keeps its own eighth. The lent eighth and compaction
quarter are the precise resources needed to publish the restored state. -/
theorem incomingRestore_au [HasExt reflectExt] (Hp : mvcc.api.persistent.law (GF := GF))
    (g : GName) (γ : ApplyNames) (π : ApplyPhys) (d : mvcc.KBReal) (D : Data)
    (γs : KVSNames) (γr : ReadNames) (A : List EntryModel) (lw : GName)
    (t : ApplyState) (γm : MvccName) (ρ : GName) (kv : GoInterface)
    (Fr : Prop) (γt : srvApi.WTNames) (log : mvcc.Log) (c : Int)
    (v : mvcc.Log × Option (List mvcc.Change)) (hl : log <+: kvModel γr.kv A)
    (hc : c ≤ crevOf γr.kv A) :
    let q := (1 : Qp).half.half.half
    let L := kvModel γr.kv A
    let cp := crevOf γr.kv A
    incomingState incomingN g (incomingShares γ π d D γs γr A lw t) (incomingPermission γm d ρ) ∗
      ghostVar g (1 : Qp).half IncomingPhase.installed ∗
      kvStoreInvG kv γm (kvNx γr) (crevOk γr) γs ∗
      winTieInv (kvNx γr) Fr (mvccLeases γm) γs γt ∗
      wStQ γs q log c ∗ ghostVar γs.st q v ∗ crOwn γs c ∗ winTok γt none ∗
      kvNx γr L ∗ crevOk γr cp ⊢
    auRestore γm (stAt L cp) (fun σ => iprop((⌜σ = stAt log c⌝ ∗ wStQ γs q L cp ∗ winTok γt none) ∗
      restoreTimerHandoff γm d D (⊤ ∖ ↑incomingN) (incomingTimerReady g γm d ρ))) := by
  intro q L cp
  iintro ⟨Hi,Hg,Hk,Htie,Hw,Hv,Hc,Hwt,Hnx,Hcp⟩
  ihave Hau := au_restore_tie_link (kvNx γr) (crevOk γr) Hp kv γm γs Fr (mvccLeases γm) γt
    log L c cp v hl hc $$ Hk Htie Hw Hv Hc Hwt Hnx Hcp
  iapply (auRestore_wand γm (stAt L cp)) $$ Hau
  iintro %σ ⟨%Hσ,Hw,Hv,Hc,Hwt⟩
  isplitl [Hw Hwt]
  · iframe Hw Hwt; ipureintro; exact Hσ
  iapply incomingRestore_handoff g γ π d D γs γr A lw t γm ρ
  iframe Hi Hg
  iunfold wStQ; iunfold crOwn at Hc; iframe Hv Hc

variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- The server calls KV.Restore with the post-lock hook still unset.
Even if Restore resumes a compaction and commits, the timer already
owns the new writer quarter. The old backend is available for Close. -/
theorem wp_incomingKVRestore [HasExt reflectExt] (Hp : mvcc.api.persistent.law (GF := GF))
    (g : GName) (γ : ApplyNames) (π : ApplyPhys) (d : mvcc.KBReal) (D : Data)
    (γs : KVSNames) (γr : ReadNames) (A : List EntryModel) (lw : GName)
    (t : ApplyState) (γm : MvccName) (ρ : GName) (ty : go.GoType) (valK : val)
    (Fr : Prop) (γt : srvApi.WTNames) (log : mvcc.Log) (c : Int)
    (v : mvcc.Log × Option (List mvcc.Change)) (hl : log <+: kvModel γr.kv A)
    (hc : c ≤ crevOf γr.kv A) (old : mvcc.KBReal) (Pold P : IProp GF)
    (u : Bool) (Ls : List w64)
    (hre : MvccReachable (stAt (kvModel γr.kv A) (crevOf γr.kv A)))
    (hit : ∀ it lid, (mvcc.pendItems (kvModel γr.kv A) []).lookup it = some lid →
      lid ∈ Ls ∧ (it.Key'.length : Int) < 2 ^ 63 - 1) :
    let q := (1 : Qp).half.half.half
    let L := kvModel γr.kv A
    let cp := crevOf γr.kv A
    let kv := interface.mkOk ty valK
    let I := incomingState (GF := GF) incomingN g (incomingShares γ π d D γs γr A lw t)
      (incomingPermission γm d ρ)
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
        I ∗ ghostVar g (1 : Qp).half IncomingPhase.installed ∗
        kvStoreInvG kv γm (kvNx γr) (crevOk γr) γs ∗
        winTieInv (kvNx γr) Fr (mvccLeases γm) γs γt ∗
        wStQ γs q log c ∗ ghostVar γs.st q v ∗ crOwn γs c ∗ winTok γt none ∗
        kvNx γr L ∗ crevOk γr cp ∗
        mvccOpen γm ∗ mvccBackend γm 1 (etcdStorage old) Pold ∗ mvccStorageForPre d P L cp u D ∗
        plHookAt d.γB (.own (1 : Qp).half) func.nil ∗ lease.leaseOwn (mvccLeases γm) Ls ∅ }}
      (App (Val #(methods ty go!"Restore" valK))
        (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be)))
    {{ RET #GoInterface.nil; mvccOpen γm ∗ mvccBackend γm TimerSlot.callerShare (etcdStorage d) P ∗
        storageRest (etcdStorage old) ∗ plHookAt d.γB (.own (1 : Qp).half) func.nil ∗
        lease.leaseOwn (mvccLeases γm) Ls (mvcc.pendItems L []) ∗
        wStQ γs q L cp ∗ winTok γt none ∗ I ∗ ghostVar g (1 : Qp).half IncomingPhase.restored ∗
        □ SnapshotRow.timer γm d ρ ∗
        ∃ k : GName, TimerSlot.observing γm d k ∗
          (∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ ⌜↑mvccN ⊆ N⌝ -∗ srvRetired ρ -∗
            TimerSlot.observing γm d k ={N}=∗ srvShareQ γm d) }} := by
  intro q L cp kv I
  haveI := Hp.1 kv γm
  haveI := kvStoreInvG_persistent Hp kv γm (kvNx γr) (crevOk γr) γs
  iintro %Φ ⟨#Hpkg,Hi,Hg,#Hk,Htie,Hw,Hv,Hc,Hwt,Hnx,Hcp,Ho,HB,Hfor,Hh,Hlo⟩ HΦ
  ihave #Hm : isMvcc kv γm $$ []
  · iunfold kvStoreInvG at Hk; icases Hk with ⟨Hmv,-⟩; iexact Hmv
  isimp only [I,incomingState] at Hi
  ihave #Hi := Hi
  ihave Hau := incomingRestore_au Hp g γ π d D γs γr A lw t γm ρ kv Fr γt log c v hl hc
    $$ [Hg Htie Hw Hv Hc Hwt Hnx Hcp]
  · iunfold incomingState; iframe Hi Hg Hk Htie Hw Hv Hc Hwt Hnx Hcp
  have hR := mvcc_wp_KVRestoreT (GF := GF) ty valK γm (etcdStorage old) d Pold P (stAt L cp)
    u Ls (.own (1 : Qp).half) func.nil iprop(True) P iprop(True) iprop(True) iprop(True)
    (fun σ => iprop(⌜σ = stAt log c⌝ ∗ wStQ γs q L cp ∗ winTok γt none))
    D (⊤ ∖ ↑incomingN) (incomingTimerReady g γm d ρ) incomingRestore_writerMask
  rw [etcdStorage_val] at hR
  iapply hR $$ [Ho HB Hfor Hh Hlo Hau] [HΦ]
  · rw [etcdStorage_hook,etcdStorage_req]
    simp only [stAt_log,stAt_crev]
    iunfold auRestore at Hau
    iframe Hpkg Hm Ho HB Hfor Hh Hlo
    isplitr; · ipureintro; exact ⟨hre,rfl⟩
    isplitr; · ipureintro; exact Or.inl trivial
    isplitr; · unfold mvcc.api.hookRun; rw [ite_eq_left rfl]; iintro ⟨H,-⟩; imodintro; iexact H
    isplitr; · iintro H; imodintro; iframe H
    isplitr; · ileft; iintro !> -; itrivial
    isplitr; · ipureintro; exact hit
    iExactEq Hau; rfl
  inext
  iintro ⟨Ho,⟨HB,%r,%k,Hobs,Hready,Hret⟩,Hold,Hh,-,Hlo,%σ,-,Hw,Hwt⟩
  icases incomingTimerReady_release g γm d ρ r k P $$ [Hready Hret] with ⟨Hg,#Htimer,Hrelease⟩
  · iframe Hready Hret
  rw [etcdStorage_hook] at *
  isimp only [stAt_log] at Hlo
  iapply HΦ
  iframe Ho HB Hold Hh Hlo Hw Hwt Hg Htimer
  isplitr
  · unfold I incomingState; iexact Hi
  iexists k; iframe Hobs Hrelease

/-- Consume SetBackend's parked state and return the apply thread at the
new generation, with the timer armed and the physical swap still to run. -/
theorem wp_incomingRestoreGuarded [HasExt reflectExt] (Hp : mvcc.api.persistent.law (GF := GF))
    (g : GName) (γ : ApplyNames) (π : ApplyPhys) (d : mvcc.KBReal) (D : Data)
    (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel) (lw : GName)
    (t : ApplyState) (srv : Loc) (ρ : GName) (ty : go.GoType) (valK : val)
    (Fr : Prop) (γt : srvApi.WTNames) (log : mvcc.Log) (c : Int)
    (s : ApplyState) (p : GName) (k0 : Nat) (γil : GName)
    (hn : uint.nat s.p ≤ uint.nat t.p) (he : t.eff = t.p)
    (ha : uint.Z t.p = uint.Z γr.raft.ai0 + A.length)
    (hclaim : claimOfP d.P D = kvClaim γr.kv A)
    (hl : log <+: kvModel γr.kv A)
    (hc : c ≤ crevOf γr.kv A) (old : mvcc.KBReal) (Pold P : IProp GF)
    (u : Bool) (Ls : List w64)
    (hre : MvccReachable (stAt (kvModel γr.kv A) (crevOf γr.kv A)))
    (hit : ∀ it lid, (mvcc.pendItems (kvModel γr.kv A) []).lookup it = some lid →
      lid ∈ Ls ∧ (it.Key'.length : Int) < 2 ^ 63 - 1) :
    let α := γ.withPh (futPhys π d.γB)
    let q := (1 : Qp).half.half.half
    let L := kvModel γr.kv A
    let cp := crevOf γr.kv A
    let kv := interface.mkOk ty valK
    let I := incomingState (GF := GF) incomingN g (incomingShares γ π d D E.γs γr A lw t)
      (incomingPermission E.γ d ρ)
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
        I ∗ ghostVar g (1 : Qp).half IncomingPhase.installed ∗
        crSwapOut γr lw E γ.ph s ∗
        (lendRead lw false -∗ unbumpWit lw -∗ srvBeOwnLent srv E lw) ∗
        ghostVar p (1 : Qp).half ρ ∗ ghostVar γ.cur (1 : Qp).half.half α.ph ∗
        inv applyN (consInv α TRow.triv (crLink γr lw k0 γil)) ∗ srvRLogLb γr.raft A ∗
        kvStoreInvG kv E.γ (kvNx γr) (crevOk γr) E.γs ∗
        winTieInv (kvNx γr) Fr (mvccLeases E.γ) E.γs γt ∗
        wStQ E.γs q log c ∗ apply.cmpRight true E c ∗ winTok γt none ∗
        kvNx γr L ∗ crevOk γr cp ∗
        mvccOpen E.γ ∗ mvccBackend E.γ 1 (etcdStorage old) Pold ∗ mvccStorageForPre d P L cp u D ∗
        plHookAt d.γB (.own (1 : Qp).half) func.nil ∗ lease.leaseOwn (mvccLeases E.γ) Ls ∅ }}
      (App (Val #(methods ty go!"Restore" valK))
        (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be)))
    {{ RET #GoInterface.nil; mvccOpen E.γ ∗ mvccBackend E.γ TimerSlot.callerShare (etcdStorage d) P ∗
        storageRest (etcdStorage old) ∗ plHookAt d.γB (.own (1 : Qp).half) func.nil ∗
        lease.leaseOwn (mvccLeases E.γ) Ls (mvcc.pendItems L []) ∗
        wStQ E.γs q L cp ∗ winTok γt none ∗
        applyThreadQ α (1 : Qp).half.half t ∗ apply.cmpRight true E cp ∗
        srvBeOwnLent srv E lw ∗ SnapshotRow.lendReturn p lw ∗
        SnapshotRow.timerOwn p E.γ d (1 : Qp).half.half ∗ □ SnapshotRow.timer E.γ d ρ }} := by
  intro α q L cp kv I
  iintro %Φ ⟨Hpkg,Hi,Hg,Hswap,Hback,Hpin,Hcur,#Hinv,#HA,Hk,Htie,Hw,Hc,Hwt,Hnx,Hcp,Ho,HB,Hfor,Hh,Hlo⟩ HΦ
  iunfold crSwapOut at Hswap
  icases Hswap with ⟨Hub,%nm,%v,%hnm,Hv,Hlent,-,Hcr⟩
  ihave Hc := Hcr $$ %c Hc
  iapply wp_fupd
  iapply wp_incomingKVRestore Hp g γ π d D E.γs γr A lw t E.γ ρ ty valK Fr γt log c v hl hc old
    Pold P u Ls hre hit $$ [Hpkg Hi Hg Hk Htie Hw Hv Hc Hwt Hnx Hcp Ho HB Hfor Hh Hlo]
      [Hub Hlent Hback Hpin Hcur HΦ]
  · iframe Hpkg Hi Hg Hk Htie Hw Hv Hc Hwt Hnx Hcp Ho HB Hfor Hh Hlo
  inext
  iintro ⟨Ho,HB,Hold,Hh,Hlo,Hw,Hwt,Hi,Hg,#Htimer,%k,Hobs,Hrelease⟩
  imod incomingRelink g γ π d D γr A lw t ρ k0 γil E nm (uint.nat s.p) hnm hn he ha hclaim
    $$ [Hi Hg Hcur Hlent] with ⟨Hthread,Hcmp,Hread,Hlend⟩
  · iframe Hi Hg Htimer Hcur Hinv Hlent HA
  ihave Hbe := Hback $$ Hread Hub
  icases SnapshotRow.packGuarded p lw ρ k E.γ d $$ [$Hpin $Hlend $Hobs $Hrelease] with ⟨Hl,Ht⟩
  imodintro
  iapply HΦ
  iframe Ho HB Hold Hh Hlo Hw Hwt Hthread Hcmp Hbe Hl Ht Htimer

end Perennial.EtcdGrove.etcd_dist.Skel

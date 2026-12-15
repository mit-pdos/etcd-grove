/- The lease-primary commit observes the installed hook's saved index.
The member's ticket turns the sync at that index into a durable bound for
the same generation before the lessor can promote. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseSpender
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryCall
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapSendBranch

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver etcd_dist.Skel
open go_etcd_io.etcd.server.v3.etcdserver.cindex _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [pkg : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

def liveRow (γ : ServerRaftNames) (reg : GName) : LeaseSpenderRow GF :=
  fun k id a f => spLive γ k id a reg f

theorem primaryForce_live
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γ : ServerRaftNames) (k : KVNames) (reg : GName) (mid clm j : w64) (γl : GName)
    (P Pc : List EntryModel) (h : k.lm = .revocable)
    (hx : (uint.nat clm, mid, j) ∈ claimsOf k Pc) (hc : uint.nat (kvClaim k Pc) = uint.nat clm)
    (heq : srvEqv γ P Pc) (hcP : uint.nat (kvClaim k P) = uint.nat clm)
    (s : Loc) (γA : ApplyNames) (ci : Loc) (E : apply.AEnv GF) (d : mvcc.KBReal)
    (TMs : TMFam GF) (TMh : ApplyNames → TMFam GF) (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hFz : tmFreezeDLawH (GF := GF) (hG := hG) γ.raft.cl TMs CIP TMh)
    (Pr : GMap GoString backend.BktData → IProp GF) (Lk : TLink GF)
    (qo : Option Qp) (st : ApplyState) (hp : st.pending = false) (hai : uint.nat st.k = P.length)
    (hpos : st.k ≠ W64 0) (Rest Ticket : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvBeHooked s γA ci γ.raft.cl E (PrW := Pr) (TMs := TMs) (TMh := TMh) ∗ E.BkTie d ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos γ.raft.cl ∗ inv applyN (consInv γA TRow.triv Lk) ∗
      kvInv γ k ∗ monoListLbOwn k.rlog Pc ∗ srvRLogLb γ P ∗
      (srvKVSyncedAt E st.k -∗ Ticket -∗ |NC={⊤}=> Ticket ∗
        ∃ cap : GName, floorMem reg cap ∗ monoNatLbOwn cap (uint.nat st.k)) ⊢
      primaryForce true (liveRow γ reg) k mid clm γl d iprop((applyThreadOpt γA qo st ∗ Rest) ∗ Ticket) := by
  iintro ⟨#Hpkg, #Hbh, Htie, #Hcii, #Htp, #Hinv, #Hki, #HPc, #HP, Hraise⟩
  iunfold srvBeHooked at Hbh
  icases Hbh with ⟨%B, %bh, %lgh, %gx, %hb, -, #Hbhk, #HhkAt, #Hbe, -⟩
  obtain ⟨hTie, hkeys, hhooks, hpk, -⟩ := hb
  ihave %he : ⌜d = B⌝ $$ [Htie]
  · rw [hTie]; iunfold srvBkTie at Htie; iexact Htie
  subst B
  iunfold srvHookLock at Hbe
  icases Hbe with ⟨%Hk, #Hbe, #Hcap, #Hcv⟩
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Pcix : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  ihave #Hreq := hFz hOn hSave hPut hUR hID hName hSafe TRow.triv γA ci
      d.γB d.P (mvcc.api.mvccW gx) d.be bh lgh hkeys (KBReal_claimHk d) hhooks st hp Lk Pr Hk qo
      $$ [Hspkg Hbpkg Hschpkg Pcix Hbhk HhkAt Hbe Hcap Hcv Hcii Htp Hinv]
  · iframe #
  iunfold primaryForce
  iintro ⟨⟨Hst, HR⟩, HT⟩
  iexists mvcc.api.mvccW gx, batchLockInv γA (TMs γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))),
    batchLockInv γA (TMh γA γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), iprop(True), Pr, Hk,
    applyThreadOpt γA qo st, (fun D => iprop(freezeYOpt γA qo st ∗ ⌜∃ t : w64, metaIs D (ciEff γA st.k, t)⌝))
  iframe Hst Hbe Hreq
  iintro %D ⟨Hy, %hm⟩ #Hsync %a %f Hrow Hnc
  imod unfreezeOpt (Rw := TRow.triv) γA qo st Lk $$ Hinv Hy with Hst
  obtain ⟨t, hm⟩ := hm
  ihave #Hsync' : srvKVSyncedAt E st.k $$ []
  · iunfold srvKVSyncedAt
    iexists d, D, st.k, t; iframe Hsync
    ipureintro
    rw [ciEff, ite_eq_right hpos] at hm
    exact ⟨hTie, hm, Int.le_refl _⟩
  imod Hraise $$ Hsync' HT Hnc with ⟨Hnc, HT, %cap, #Hm, #Hlb⟩
  ihave ⟨Hr, %hf⟩ := Hrow $$ %h
  ihave #Hlb' : monoNatLbOwn (GF := GF) cap P.length $$ []
  · rw [← hai]; iexact Hlb
  iunfold liveRow at Hr
  imod spLive_spend γ k mid a reg cap f P Pc (uint.nat clm) j γl h hx hc heq hcP hf
    $$ [$Hki $HPc $HP $Hm $Hlb' $Hnc $Hr] with ⟨Hnc, Hr, Hrec⟩
  imodintro; iframe Hnc Hst HR HT
  isplitl [Hrec]
  · iintro -; iExactEq Hrec; rfl
  · iintro - -; iExactEq Hr; rfl

end Perennial.EtcdGrove

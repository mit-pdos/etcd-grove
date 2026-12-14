/- I-B, I-L. Supply the commit observer for incoming snapshots, including
the interval after restoring the store and before relinking apply. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingPhaseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingMasksLinked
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

/-- The observer takes its one credit from the bbolt commit. No credit
is charged at SetBackend or at relink. -/
theorem incomingRead_of_state (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF))
    (kv : GoInterface) (γm : MvccName) (γr : ReadNames) (on : Bool) (nm : SrvLate)
    (hbase : γr.raft = lateRN γr.raft.raft nm) (hkv : nm.γk = γr.kv)
    (fresh : Bool) (d : mvcc.KBReal) (ρ : GName) (γ : ApplyNames) (π : ApplyPhys)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (path : GoString) (hns : d.γB.db.ns = dbNs path)
    (hP : ciKeys d.P) (hbp : mvcc.bridgeParams d.P)
    (hc : d.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (lw γil g : GName) (k0 : Nat) (hz : γr.raft.ai0 = W64 0)
    (D : Data) (A : List EntryModel) (u : Bool) (t : ApplyState) (ht : t.k = W64 0)
    (hm : metaIs D π.m0) (hlen : uint.nat (metaIdx D) = A.length)
    (hst : imageStOk (kvModel γr.kv A) (crevOf γr.kv A))
    (hclaim : claimOfP d.P D = kvClaim γr.kv A) (hpos : 0 < uint.nat (metaIdx D)) :
    let α := γ.withPh (futPhys π d.γB)
    let cl := γr.raft.raft.cl
    let tag := some (uint.nat π.m0.1)
    let T := if fresh then freshRtMeta (GF := GF) cl tag lw else rtMeta cl tag
    let TM := heldClaimRow T lw Ir Q α α.ph d.γB d.P iprop(True) (fun _ => iprop(True))
    let L := incomingShares (GF := GF) γ π d D nm.γs γr A lw t
    let F := incomingPermission (GF := GF) γm d ρ
    incomingState incomingN g L F ∗ kvStoreInv kv γm γr on nm.γs ∗ srvRaftLogInv γr.raft ∗
      latePub lw nm ∗ mvccImage D (kvModel γr.kv A) (crevOf γr.kv A) u ∗ srvRLogLb γr.raft A ⊢
    incomingRead γr k0 lw γil ρ α d TM := by
  intro α cl tag T TM L F
  haveI : Persistent (kvStoreInv (GF := GF) kv γm γr on nm.γs) := by
    rw [kvStoreInv_eq]; exact kvStoreInvG_persistent Hp _ _ _ _ _
  obtain ⟨hN,hT,hK,hM⟩ := incomingRead_masks d path hns
  have hD := metaIdx_of_metaIs hm
  unfold incomingState incomingRead
  iintro ⟨#Hi,#Hkv,#Hlog,#Hpub,#Himg,#HA⟩ !> %s %mi %w %S %X Hlc %hle - Hrows
  imod inv_acc hN $$ Hi with ⟨Hb,Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hb with ⟨%i,Hg,Hl,Hf⟩
  ihave Hback : iprop(L i ∗ F i ={(((⊤ ∖ ↑d.γB.db.ns) ∖ ↑cmtN) ∖ ↑applyN) ∖ ↑incomingN,
      ((⊤ ∖ ↑d.γB.db.ns) ∖ ↑cmtN) ∖ ↑applyN}=∗ True) $$ [Hclose Hg]
  · iintro H
    imod Hclose $$ [Hg H] with -
    · inext; iexists i; iframe Hg H
    imodintro; itrivial
  let O := obsInX d.γB d.P (mvccW d.gx) (incomingHeld T γ π d.P lw Ir Q d.γB) S X
  let C := iprop(consInvAt (GF := GF) α s mi w ∨ consFrozen α s mi w)
  have hpin : O ∗ C ∗ ghostVar γ.st (1 : Qp).half t ⊢
      ⌜metaIdx S = metaIdx D⌝ ∗ (O ∗ C ∗ ghostVar γ.st (1 : Qp).half t) := by
    apply persistent_entails_right
    iintro ⟨Ho,HC,Hst⟩
    icases incomingHeld_preIndex fresh cl tag γ π d lw Ir Q hP hc S X s mi w $$ [$Ho $HC Hst] with ⟨%he,-⟩
    · iexists t; iframe Hst; ipureintro; exact ht
    ipureintro; exact he.trans hD.symm
  cases i
  case unopened =>
    icases Hrows with ⟨HC,-,Ho,-⟩
    iunfold obsInX at Ho
    icases Ho with ⟨-,Hb,-⟩
    iexfalso
    iapply incomingHeld_beforeSwap α TM s mi w $$ [$Hb $HC Hl]
    iExactEq Hl; rfl
  case installed =>
    isimp only [L, incomingShares] at Hl
    icases Hl with ⟨⟨Hst,Hck⟩,Hv⟩
    icases Hrows with ⟨HC,HL,Ho,Hpr⟩
    icases hpin $$ [$Ho $HC $Hst] with ⟨%hi,Ho,HC,Hst⟩
    icases incomingHeld_pre fresh γr k0 tag γ π d lw Ir Q hP hbp hc D S X A u hi hlen hst hclaim hpos
      $$ [$Himg $HA $Ho $Hv $Hck] with ⟨Ho,Hv,Hck,Hsaved⟩
    imod Hback $$ [Hst Hv Hck Hf] with -
    · isplitl [Hst Hv Hck]; · simp only [L, incomingShares]; iframe Hst Hck Hv
      iexact Hf
    imodintro
    isplitl [HC HL Ho Hpr]
    · isplitl [HC]; · iExactEq HC; rfl
      iframe HL Hpr; iExactEq Ho; rfl
    iright; iright; iexact Hsaved
  case restored =>
    isimp only [L, incomingShares] at Hl
    isimp only [F, incomingPermission] at Hf
    ihave #Htimer := Hf
    icases Hl with ⟨⟨Hst,Hck⟩,%pd,Hs,Hc⟩
    icases Hrows with ⟨HC,HL,Ho,Hpr⟩
    icases hpin $$ [$Ho $HC $Hst] with ⟨%hi,Ho,HC,Hst⟩
    imod incomingHeld_restored Hp Hr _ hT hK hM kv γm γr on nm.γs fresh d ρ γ π k0 lw tag Ir Q
      hP hc D S X A pd hi hlen hclaim hpos $$ [$Hkv $Htimer $HA $Ho $Hs $Hc $Hck]
      with ⟨Ho,⟨Hs,Hc,Hck⟩,Hsaved⟩
    imod Hback $$ [Hst Hck Hs Hc] with -
    · isplitl
      · simp only [L, incomingShares]; iframe Hst Hck; iexists pd; iframe Hs Hc
      simp only [F, incomingPermission]; imodintro; iexact Htimer
    imodintro
    isplitl [HC HL Ho Hpr]
    · isplitl [HC]; · iExactEq HC; rfl
      iframe HL Hpr; iExactEq Ho; rfl
    iright; iexact Hsaved
  case linked =>
    isimp only [F, incomingPermission] at Hf
    ihave #Htimer := Hf
    have hi : 0 < uint.nat (metaIdx S) := by
      rw [hD] at hpos
      exact Nat.lt_of_lt_of_le hpos hle
    imod incomingHeld_live Hp Hr _ hT hK hM kv γm γr on nm hbase hkv fresh d ρ γ π tag Ir Q
      hP hc S X s mi w lw γil k0 hz hi $$ [$Hkv $Htimer $Hlog $Hpub Hl Hrows] with ⟨Hl,Hrows,Hres⟩
    · isplitl [Hl]; · iExactEq Hl; rfl
      iExactEq Hrows; rfl
    imod Hback $$ [Hl] with -
    · isplitl; · iExactEq Hl; rfl
      simp only [F, incomingPermission]; imodintro; iexact Htimer
    imodintro; iframe Hres; iExactEq Hrows; rfl
  case retired =>
    isimp only [F, incomingPermission] at Hf
    ihave #Hret := Hf
    imod Hback $$ [Hl] with -
    · iframe Hl; iExactEq Hret; rfl
    imodintro; iframe Hrows; iright; ileft; iexact Hret

end Perennial.EtcdGrove.etcd_dist.Skel

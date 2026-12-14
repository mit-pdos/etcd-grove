module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshBeforeNew
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStageLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6200000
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


/-- Once the store is published, use the completed rest marker to
supply the empty-prefix case even though the opening index is zero. -/
theorem freshHeld_published (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (E : CoPset) (ht : ↑SnapshotRow.timerN ⊆ E) (hk : ↑kvsN ⊆ E ∖ ↑SnapshotRow.timerN)
    (hm : ↑mvccN ⊆ (E ∖ ↑SnapshotRow.timerN) ∖ ↑kvsN)
    (kv : GoInterface) (γm : MvccName) (γr : ReadNames) (on : Bool) (nm : SrvLate)
    (hbase : γr.raft = lateRN γr.raft.raft nm) (hkv : nm.γk = γr.kv)
    (gr : GName) (d : mvcc.KBReal) (ρ : GName) (γ : ApplyNames) (π : ApplyPhys)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hP : ciKeys d.P) (hc : d.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (S : Data) (X : VData) (s : ApplyState) (mi : w64) (w : Bool)
    (lw γil : GName) (k0 : Nat)
    (hz : γr.raft.ai0 = W64 0)
    (hp : ∀ b ∈ mvcc.restBuckets, d.P.RB b = true) :
    let α := γ.withPh (futPhys π d.γB)
    let cl := γr.raft.raft.cl
    let T := freshRtMeta cl none lw
    let O := obsInX d.γB d.P (mvccW d.gx) (incomingHeld T γ π d.P lw Ir Q d.γB) S X
    let R := iprop((consInvAt α s mi w ∨ consFrozen α s mi w) ∗ consLk α (crLink γr lw k0 γil) s ∗
      O ∗ freshRestPr γr k0 α.ph.ls lw gr (rbData d.P S))
    kvStoreInv kv γm γr on nm.γs ∗ □ SnapshotRow.timer γm d ρ ∗ srvRaftLogInv γr.raft ∗
      latePub lw nm ∗ lendRead lw false ∗ freshRestHot gr ∗ srvHk γr k0 (uint.nat π.m0.1) d.P S ∗ R
      ={E}=∗ lendRead lw false ∗ R ∗ (applyRetired α ∨ srvRetired ρ ∨ hkSavedRows γr k0 S) := by
  intro α cl T O R
  unfold R O
  iintro ⟨Hkv,#Htimer,#Hlog,#Hpub,Hlend,#Hhot,#Hhk,HC,HL,Ho,Hpr⟩
  icases freshRestPr_zero γr k0 (uint.nat π.m0.1) α.ph.ls lw gr d.P S hp hz $$ [$Hhot $Hpr $Hhk] with
    ⟨Hpr,%hzero⟩
  icases incomingHeld_rt true cl none γ π d.P lw Ir Q d.γB hP hc (mvccW d.gx) S X $$ [Ho] with ⟨Ho,Hback⟩
  · iExactEq Ho; rfl
  iunfold freshRestPr at Hpr
  icases Hpr with ⟨Hpr,Hguard⟩
  imod SnapshotRow.readSaved Hp Hr E ht hk hm kv γm γr on nm hbase hkv d ρ α none
    (Ir d.γB) (Q d.γB) hP S X s mi w lw γil k0 hz hzero $$
    [$Hkv $Htimer $Hlog $Hpub $HL $HC $Hpr Ho] with ⟨⟨HC,Hpr,Ho⟩,Hout⟩
  · iExactEq Ho; rfl
  icases Hout with (⟨HL,Hres⟩ | ⟨Hlent,-⟩)
  · imodintro
    iframe Hlend HC HL Hres
    isplitl [Hback Ho]
    · ihave Hobs := Hback $$ [Ho]
      · iExactEq Ho; rfl
      iExactEq Hobs; rfl
    iunfold freshRestPr; iframe Hpr Hguard
  iunfold lendRead at Hlend
  icases Hlend with ⟨%nm',#Hp',Hf⟩
  iunfold latePub at Hpub Hp'
  icombine Hpub Hp' gives %heq
  have he := Option.some_inj.mp heq.2
  subst nm'
  iunfold lentAt at Hlent
  icases Hlent with ⟨-,Ht⟩
  iexfalso; icombine Hf Ht gives %h; exact absurd h.2 (by decide)

end Perennial.EtcdGrove.etcd_dist.Skel

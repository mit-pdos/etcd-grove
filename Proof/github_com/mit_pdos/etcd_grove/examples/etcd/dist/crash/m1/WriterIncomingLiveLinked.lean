/- I-B, I-L. Once Restore hands the image to the store, the registered
timer reader can use the same saved-row proof as ordinary apply. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingCommit
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingPre
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStageLinked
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

/-- A read at unchanged buckets can temporarily use the ordinary writer
predicate. Its boot-window alternative can only come back on the empty
prefix, where the original image already supplies the stronger fact. -/
theorem srvPrI_read (γr : ReadNames) (k0 : Nat) (ls : GName) (v : GMap GoString BktData) :
    srvPrI (GF := GF) γr k0 ls v ⊢ srvPr γr k0 ls v ∗ (srvPr γr k0 ls v -∗ srvPrI γr k0 ls v) := by
  unfold srvPrI srvPr
  iintro ⟨%A,#HA,Hn,%hI⟩
  ihave #Hlb := monoNatLbOwn_get ls (1 : Qp).half A.length $$ Hn
  isplitl [Hn]
  · iexists A; iframe HA Hn; ipureintro; exact Or.inl hI
  iintro ⟨%B,#HB,Hn,%hb⟩
  ihave %hle := monoNatLbOwn_valid ls _ _ _ $$ Hn Hlb
  iexists B; iframe HB Hn
  ipureintro
  rcases hb with hb | ⟨rfl, _⟩
  · exact hb
  have ha : A = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle.2)
  exact ha ▸ hI

/-- Live branch of the incoming image reader. The caller retains the
unlent share and the exact lock state, including fresh-start metadata. -/
theorem incomingHeld_live (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (E : CoPset) (ht : ↑SnapshotRow.timerN ⊆ E) (hk : ↑kvsN ⊆ E ∖ ↑SnapshotRow.timerN)
    (hm : ↑mvccN ⊆ (E ∖ ↑SnapshotRow.timerN) ∖ ↑kvsN)
    (kv : GoInterface) (γm : MvccName) (γr : ReadNames) (on : Bool) (nm : SrvLate)
    (hbase : γr.raft = lateRN γr.raft.raft nm) (hkv : nm.γk = γr.kv)
    (fresh : Bool) (d : mvcc.KBReal) (ρ : GName) (γ : ApplyNames) (π : ApplyPhys)
    (tag : Option Nat) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hP : ciKeys d.P) (hc : d.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (S : Data) (X : VData) (s : ApplyState) (mi : w64) (w : Bool)
    (lw γil : GName) (k0 : Nat)
    (hz : γr.raft.ai0 = W64 0) (hi : 0 < uint.nat (metaIdx S)) :
    let α := γ.withPh (futPhys π d.γB)
    let cl := γr.raft.raft.cl
    let T := if fresh then freshRtMeta cl tag lw else rtMeta cl tag
    let O := obsInX d.γB d.P (mvccW d.gx) (incomingHeld T γ π d.P lw Ir Q d.γB) S X
    let R := iprop((consInvAt α s mi w ∨ consFrozen α s mi w) ∗ consLk α (crLink γr lw k0 γil) s ∗
      O ∗ srvPrI γr k0 α.ph.ls (rbData d.P S))
    kvStoreInv kv γm γr on nm.γs ∗ □ SnapshotRow.timer γm d ρ ∗ srvRaftLogInv γr.raft ∗
      latePub lw nm ∗ lendRead lw false ∗ R
      ={E}=∗ lendRead lw false ∗ R ∗ (applyRetired α ∨ srvRetired ρ ∨ hkSavedRows γr k0 S) := by
  intro α cl T O R
  unfold R O
  iintro ⟨Hkv,#Htimer,#Hlog,#Hpub,Hlend,HC,HL,Ho,Hpr⟩
  icases incomingHeld_rt fresh cl tag γ π d.P lw Ir Q d.γB hP hc (mvccW d.gx) S X $$ Ho with ⟨Ho,Hback⟩
  icases srvPrI_read γr k0 α.ph.ls (rbData d.P S) $$ Hpr with ⟨Hpr,Hret⟩
  imod SnapshotRow.readSaved Hp Hr E ht hk hm kv γm γr on nm hbase hkv d ρ α tag
    (Ir d.γB) (Q d.γB) hP S X s mi w lw γil k0 hz (by omega) $$
    [$Hkv $Htimer $Hlog $Hpub $HL $HC $Hpr Ho] with ⟨⟨HC,Hpr,Ho⟩,Hout⟩
  · iExactEq Ho; rfl
  icases Hout with (⟨HL,Hres⟩ | ⟨Hlent,-⟩)
  · imodintro
    iframe Hlend HC HL Hres
    isplitl [Hback Ho]; · iapply Hback; iExactEq Ho; rfl
    iapply Hret $$ Hpr
  iunfold lendRead at Hlend
  icases Hlend with ⟨%nm',#Hp',Hf⟩
  iunfold latePub at Hpub Hp'
  icombine Hpub Hp' gives %heq
  have he := Option.some_inj.mp heq.2
  subst nm'
  iunfold lentAt at Hlent
  icases Hlent with ⟨-,Ht⟩
  iexfalso; icombine Hf Ht gives %h; exact absurd h.2 (by decide)

/-- Restore has published the new image, but the apply link is still
lent. Use the returned log and compaction shares directly until relink. -/
theorem incomingHeld_restored (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (E : CoPset) (ht : ↑SnapshotRow.timerN ⊆ E) (hk : ↑kvsN ⊆ E ∖ ↑SnapshotRow.timerN)
    (hm : ↑mvccN ⊆ (E ∖ ↑SnapshotRow.timerN) ∖ ↑kvsN)
    (kv : GoInterface) (γm : MvccName) (γr : ReadNames) (on : Bool) (γs : KVSNames)
    (fresh : Bool) (d : mvcc.KBReal) (ρ : GName) (γ : ApplyNames) (π : ApplyPhys)
    (k0 : Nat) (lw : GName) (tag : Option Nat) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hP : ciKeys d.P) (hc : d.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (D S : Data) (X : VData) (A : List EntryModel) (pd : Option (List mvcc.Change))
    (hi : metaIdx S = metaIdx D) (hlen : uint.nat (metaIdx D) = A.length)
    (hclaim : claimOfP d.P D = kvClaim γr.kv A) (hpos : 0 < uint.nat (metaIdx D)) :
    let cl := γr.raft.raft.cl
    let Pkh := incomingHeld (if fresh then freshRtMeta cl tag lw else rtMeta cl tag) γ π d.P lw Ir Q d.γB
    let O := obsInX d.γB d.P (mvccW d.gx) Pkh S X
    let q := (1 : Qp).half.half.half
    let M := iprop(ghostVar γs.st q (kvModel γr.kv A, pd) ∗ ghostVar γs.cr (1 : Qp).half.half (crevOf γr.kv A) ∗
      dghostVar π.ck (DFrac.own q) (claimOfP d.P D))
    kvStoreInv kv γm γr on γs ∗ □ SnapshotRow.timer γm d ρ ∗ srvRLogLb γr.raft A ∗ O ∗ M
      ={E}=∗ O ∗ M ∗ (srvRetired ρ ∨ hkSavedRows γr k0 S) := by
  intro cl Pkh O q M
  unfold O M
  iintro ⟨Hkv,#Htimer,#HA,Ho,Hs,Hc,Hck⟩
  imod SnapshotRow.read Hp Hr E ht hk hm kv γm γr on γs d ρ Pkh S X q (1 : Qp).half.half
    (kvModel γr.kv A) pd (crevOf γr.kv A) $$ [$Hkv $Htimer $Hs $Hc $Ho] with ⟨Hs,Hc,Ho,Hread⟩
  imodintro
  icases Hread with (#Hret | ⟨%hst,%u,#Himg⟩)
  · iframe Hs Hc Hck Ho; ileft; iexact Hret
  icases incomingHeld_pinned fresh γr k0 tag γ π d lw Ir Q hP hc D S X A u hi hlen hst hclaim hpos
    $$ [$Himg $HA $Ho $Hck] with ⟨Ho,Hck,Hrows⟩
  iframe Hs Hc Hck Ho; iright; iexact Hrows

end Perennial.EtcdGrove.etcd_dist.Skel

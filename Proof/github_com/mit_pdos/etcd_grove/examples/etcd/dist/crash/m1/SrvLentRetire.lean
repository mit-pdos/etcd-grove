/- I-F, I-L, I-B. Separate durable replacement from the apply switch. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentGeneration

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B. A replacement file starts with its actual snapshot provenance.
The stored configuration supplies the committed log at this index. -/
theorem writer_snapshot_pair (γ : SrvRaft) (o : Prop) (j : Nat) (D : Data) :
    dbCertS (GF := GF) γ (some j) D ⊢ dsKBP γ o (some j) D D := by
  iintro #Hd
  ihave #Hcopy := Hd
  iunfold dbCertS at Hcopy
  icases Hcopy with ⟨-, ⟨%m, #Hconf, -⟩, -⟩
  icases confAt_committed γ.cl _ m $$ Hconf with ⟨%C, #Hlb, %hb⟩
  ihave #Hp : dbCertP γ o (some j) D $$ []
  · iunfold dbCertS at Hd
    icases Hd with ⟨#Hi, Hm, #Hr⟩
    iunfold dbCertP
    iframe Hm Hr; ileft; iexact Hi
  iunfold dsKBP
  iexists C
  iunfold skelClb
  iframe Hlb Hp
  isplitr
  · ipureintro
    have hi := (Img_dataOf_iff C D).2 hb
    exact ⟨hi, hi, Nat.le_refl _⟩
  iintro %hne
  exact False.elim (hne rfl)

/-- I-B. The directory owner can always extract the real pair for the
currently named file. The retirement receipt is specific to this open. -/
theorem writer_current (ρ : GName) (K : IProp GF) :
    srvLive ρ ∗ (srvRetired ρ ∨ K) ⊢ srvLive ρ ∗ K := by
  iintro ⟨Hl, (#Hr | HK)⟩
  · iexfalso; iapply srvLive_retired ρ $$ [$Hl $Hr]
  · iframe Hl HK

/-- I-S. A sync on a detached file yields only its receipt. It gives no
lower bound on the new cap. -/
theorem writer_sync_lift (ρ : GName) (KB : Data → Data → IProp GF) (Out : Data → IProp GF) :
    kbSyncI KB Out ⊢ kbSyncI (fun Dl Dn => iprop(srvRetired ρ ∨ KB Dl Dn))
      (fun D => iprop(srvRetired ρ ∨ Out D)) := by
  unfold kbSyncI
  iintro #H !> %Dl %Dn (#Hr | HK)
  · imodintro
    isplitr
    · ileft; iexact Hr
    · iintro !>; ileft; iexact Hr
  imod H $$ %Dl %Dn HK with ⟨HK, #Ho⟩
  imodintro
  isplitl
  · iright; iexact HK
  · iintro !>; iright; iexact Ho

end Perennial.EtcdGrove.etcd_dist.Skel

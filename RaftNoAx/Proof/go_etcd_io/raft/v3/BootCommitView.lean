-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/BootCommitView.lean` (etc/copy-part.py; rerun it, do not edit).
/- I-R. Read-only projection of the committed entry used by boot catch-up. -/
module
public import RaftNoAx.Proof.go_etcd_io.raft.v3.BootFixFacts
import all RaftNoAx.Proof.go_etcd_io.raft.v3.BootFixFacts
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeRule
import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.BootFix
public import RaftNoAx.Spec.go_etcd_io.raft.v3.RaftBootFix
import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Enter
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeChan
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeRule
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNode
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApi
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApiDec

@[expose] public section
noncomputable section
namespace Perennial
namespace EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- I-R. Restrict the commit certificate to the installed index. The
same witness gives a full prefix for a replacement snapshot. -/
theorem bootCommit_view (γ : Cluster) (N : Namespace) (E : CoPset) (hE : ↑N ⊆ E)
    (l : List LogEntry) (ci : Nat) (e : LogEntry) (rt c : w64)
    (hi : 0 < ci) (hi64 : ci < 2 ^ 64) (hl : l[ci - 1]? = some e)
    (hc : ci ≤ uint.nat c) (hr : rt ≠ W64 0) :
    isCluster (GF := GF) γ N ∗ isCommittedLogLb γ l ∗ committedAtTerm γ N rt c ⊢ |={E}=>
      ⌜uint.Z e.term ≤ uint.Z rt⌝ ∗ committedAtTerm γ N rt (W64 ci) ∗
      ∃ fp : List EntryM, ⌜FullOk (entryID.mk e.term (W64 ci)) fp⌝ ∗
        isCommittedLogLb γ (strip fp) := by
  iintro ⟨#Hcl, #Hlb, #Hcat⟩
  imod (entails_wand (bootCommit_facts γ N E hE l ci e rt c hi hl hc hr)) $$ [] with
    ⟨%F, %hf, #Hlog, #Hc, #Hk, #Ht⟩
  · iframe Hcl Hlb Hcat
  obtain ⟨hw, hterm, hle, -⟩ := hf
  have hci : uint.Z (W64 ci) ≤ uint.Z c := by word
  have hp : F.take (uint.Z (W64 ci)).toNat <+: F.take (uint.Z c).toNat := by
    rw [show F.take (uint.Z (W64 ci)).toNat = (F.take (uint.Z c).toNat).take (uint.Z (W64 ci)).toNat by
      rw [List.take_take]; congr 1; omega]
    exact List.take_prefix _ _
  ihave #Hk' := isCommitted_mono _ _ _ hp $$ Hk
  ihave #Hc' := commitIn_le _ F c (W64 ci) rt hw hci $$ Hlog Hc
  ihave #Hw : commitWit (GF := GF) (ApiImpl.Cluster.raft γ) rt (W64 ci) $$ []
  · unfold commitWit
    iexists F
    iframe Hlog Hc' Hk'
    ipureintro; exact hw
  iunfold isCluster at Hcl
  iunfold ApiImpl.isClusterU at Hcl
  icases Hcl with ⟨-, #Hci, -⟩
  imod ApiImpl.committedAtTerm_of_raft γ N E hE rt (W64 ci) $$ Hci Hw Ht with Hcat'
  imod ApiImpl.api_committed_lb γ N E hE _ $$ Hci Hk' with ⟨Hlb', -⟩
  imodintro
  iunfold committedAtTerm
  iframe Hcat'
  isplitr
  · ipureintro; exact hle
  iexists F.take (uint.Z (W64 ci)).toNat
  iunfold isCommittedLogLb
  iframe Hlb'
  ipureintro; exact FullOk_take F e.term (W64 ci) hw hterm

end EtcdGrove
end Perennial

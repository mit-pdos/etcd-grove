/-
**A started member's store answers the trivial contract** (#99, helper "http", 2026-12-19): from the server's peer
footprint (`srvPeerServeOk`, its read view's KV invariant), each `HashByRev` read's atomic update for the answer
contract that claims nothing (`hkvAnsSrc E.γ (fun _ _ => True)`). The interim source the dist member's run
(`MainLogger.wp_proofRunC`, `wp_proofRunB`) gives the peer hashKV route while the network's `hkv` claims nothing
(`memberNet`'s); the cluster's contract (`CorruptionCheck.hkvMemberAns`) has its source from
`CorruptionCheck.hkvAnsSrc_of_store`, which needs the member's names to be the history's (`v3rpc.memberOf`).
Untrusted: a proved lemma. Lean-first.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintRegistered
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerServeOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVPeerSource

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode mvcc.api
open go_etcd_io.etcd.server.v3.storage.mvcc

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- See the file header. -/
theorem hkvAnsSrc_trivial (hp : persistent.law (GF := GF)) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    srvPeerServeOk s E ρ ⊢ hkvAnsSrc E.γ (fun _ _ => iprop(True)) := by
  haveI := fun σ => hp.2.2.2.2.2.1 E.γ σ
  haveI : Persistent (srvApi.kvStoreInv (GF := GF) E.kv E.γ ρ.rd false E.γs) := by
    rw [srvApi.kvStoreInv_eq]
    exact srvApi.kvStoreInvG_persistent hp E.kv E.γ _ _ E.γs
  iintro #Hpso
  ihave ⟨%on, #Hr⟩ := srvPeerServeOk_read s E ρ $$ Hpso
  iunfold isServerReadM at Hr
  icases Hr with ⟨%v, #Hf⟩
  iunfold srvReadFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hki, -⟩
  iunfold srvKVInvsU at Hki
  icases Hki with ⟨Hki, -⟩
  iunfold srvKVInvs at Hki
  icases Hki with ⟨-, -, -, -, #Hstore, %hcp, %hnx, -⟩
  ihave #Hk : srvApi.kvStoreInv (GF := GF) E.kv E.γ ρ.rd false E.γs $$ []
  · rw [srvApi.kvStoreInv_eq, show srvApi.kvNx (GF := GF) ρ.rd = E.Nx from hnx.symm,
      show srvApi.crevOk (GF := GF) ρ.rd = E.Cp from hcp.2.symm]
    iexact Hstore
  iunfold srvApi.kvStoreInv at Hk
  icases Hk with ⟨-, #Hinv⟩
  iunfold hkvAnsSrc
  iintro !> %rev
  iunfold srvApi.auRead
  iauintro
  unfold atomic_acc
  have Hdisj := srvApi.kvsN_mvccN
  iinv Hinv with ⟨%σ, >Hs, Hst, Hcr, Hsl, Hnl, >#Hnx, Hnx', Hrc, >#Hco⟩ Hclose
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑mvccN) \ ↑srvApi.kvsN from
    Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hs
  isplit
  · iintro Hs
    imod Hclose2 with -
    imod Hclose $$ [Hs Hst Hcr Hsl Hnl Hnx' Hrc] with -
    · inext; iexists σ; iframe; iframe Hnx Hco
    imodintro; iempintro
  · iintro Hs
    imod Hclose2 with -
    imod Hclose $$ [Hs Hst Hcr Hsl Hnl Hnx' Hrc] with -
    · inext; iexists σ; iframe; iframe Hnx Hco
    imodintro
    iunfold hkvSample
    iintro !> %kh %cur %_
    itrivial

/-- The default of the member run's `hkv` tie (`MainLogger.wp_proofRunC`, `wp_proofRunB`): at a network names `γn` equal to
`memberNet …` (whose `hkv` claims nothing), the trivial contract's content implies it. -/
macro "hkv_tie_trivial" : tactic =>
  `(tactic| (intro R w; subst_vars; show _ ⊢ iprop(True); iintro -; ipureintro; trivial))

/-- The default of the member run's answer source: `hkvAnsSrc_trivial` at mvcc's proved `persistent.law`. -/
macro "hkv_src_trivial" : tactic =>
  `(tactic| exact fun s E ρ _ _ => _root_.Perennial.EtcdGrove.etcd_dist.hkvAnsSrc_trivial
    _root_.Perennial.EtcdGrove.mvcc.api.mvccApi_persistent_law_holds s E ρ)

end Perennial.EtcdGrove.etcd_dist
end

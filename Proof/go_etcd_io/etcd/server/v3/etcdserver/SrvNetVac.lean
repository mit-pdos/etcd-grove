/-
**`srvNet`'s vacuous not-found evidence** (#90 R2 (iv-b), 2026-12-13: moved out of `RenewForward.lean`, which
imports `SrvLink`, so that the examples' member proofs can import it; not into `SrvNet.lean`, whose cone is large).
Where the peer addresses do not route `/leases` (`γ.lr = false`), the transport mux's own `404` needs no evidence.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvNet

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (#90 R2 (iv-b)) **Where the peer addresses do not route `/leases`, the not-found evidence is free**: the
transport mux served directly at a peer address answers a forwarded renewal with its own `404`. -/
theorem srvNet_nfP_vac (γ : SrvRaft) (hlr : γ.lr = false) (id : w64) : ⊢ (srvNet (GF := GF) γ).nfP id := by
  show ⊢ iprop(⌜γ.lr = false⌝ ∨ ∃ γk : KVNames, dghostVar γ.kvp DfracDiscarded γk ∗
      (⌜γk.lm = .revocable⌝ -∗ ⌜γk.au = true⌝ ∨ revokedK γk id))
  ileft; ipureintro; exact hlr

/-- `srvNet_nfP_vac` for a network whose payload is `srvNet γ`: `raftNfVac (netRh γn)`, unfolded (`raftNfVac` is
`Stream.lean`'s, `netRh`'s `γn` field is `γn`). -/
theorem srvNet_nfP_vacN (γn : NetNames GF) (γ : SrvRaft) (h : γn.N = srvNet γ) (hlr : γ.lr = false) :
    ∀ id : w64, ⊢ γn.N.nfP id := by
  intro id; rw [h]; exact srvNet_nfP_vac γ hlr id

end defs

end EtcdGrove
end Perennial

end

/- Lean-first (no Rocq counterpart).

# The quota workload's share (#102 item 16, 2026-12-24)

- `quotaRegs Γ eps`: every member's address with the services it serves (KV and Maintenance), one view for all;
- `quotaShare eps`: `RunQuota`'s share: those, the clients' half of the KV with the right to step it (no other workload
  beside it writes), and the right to disarm (`disarmPend`; the start gives it to no other workload).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DisarmRight
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVHalf
public import Proof.go_etcd_io.etcd.client.v3.EtcdModelKV
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintCallerAddr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxTxn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KvDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

/-- **The members' addresses `eps` at the view `Γ`**, each with its Maintenance table (persistent). -/
def quotaRegs (Γ : DistView) (eps : List GoString) : IProp GF :=
  iprop(⌜eps ≠ [] ∧ ∀ ep ∈ eps, addrOk ep = true⌝ ∗
    [∗list] ep ∈ eps, ∃ (mid : w64) (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF),
      maintCallerAt (Gg := Gg) ep Γ none mid H fl)

instance quotaRegs_persistent (Γ : DistView) (eps : List GoString) : Persistent (quotaRegs (Gg := Gg) Γ eps) := by
  unfold quotaRegs; infer_instance

/-- **The quota workload's orchestrator share at the endpoints `eps`** (`RunQuota.spec`'s; see the file header): auth is
off, a compaction at the current revision is allowed (`cret = 0`), and the store starts empty. -/
def quotaShare (eps : List GoString) : IProp GF :=
  iprop(∃ (Γ : DistView) (γr : ServerRaftNames) (γs : GName) (σ₀ : KVState),
    ⌜Γ.auth = false ∧ Γ.kv.cret = 0 ∧ KVFresh σ₀ ∧ σ₀.kvs = [] ∧ σ₀.changes = [[]] ∧ KMStateOk σ₀⌝ ∗
    membersAt (Gg := Gg) eps Γ ∗ kvInv γr Γ.kv ∗ quotaRegs (Gg := Gg) Γ eps ∗
    kvHalfAt (Gg := Gg) Γ.kv γs ∗ ghostVar γs (1 : Qp).half σ₀ ∗ disarmPend Γ.kv)

end shares

end etcd_dist_client
end EtcdGrove
end Perennial

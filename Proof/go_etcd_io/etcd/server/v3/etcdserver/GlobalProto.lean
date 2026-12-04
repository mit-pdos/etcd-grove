/-
**The protocol vocabulary is global** (#84 S2, 2026-12-03; `notes/net-http-multimachine-plan.md`
§2.5): a regression check, no declarations. In a distributed run every machine has its own
`HeapGS ⟨G, L⟩`, one global ghost state `G` and a local `L` of its own; the protocol values that
cross machines (rafthttp's `raftProto`, the server's network payload `srvNet`, its image
certificate `srvImageM`) must be one term on every machine, so that the start, at `G` alone, can
name them. Each `example` checks that the term at `⟨G, L₁⟩` and at `⟨G, L₂⟩` (both at the program's
Go context `lctx`) is the same by `rfl`,
with plain imports (no `import all`): it fails if a definition of their closure starts reading the
local ghost state, or is sealed over `HeapGS` (as `mvcc.api.mvccImage` was until S2, which stated
it over `GooseGlobalGS`). `srvNet` also ignores the member's `MemoryStorage` registry name `reg`
(members' records are `{ γ with reg := r }`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Stream

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section global
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors}
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable (G : GooseGlobalGS HasLC.hasLC GF) (L₁ L₂ : GooseLocalGS GF)

-- Two machines' ghost states `⟨G, L₁⟩`, `⟨G, L₂⟩`: one global `G`, local ones of their own, both at
-- the Go context `lctx` of the program's instances (`go.Semantics`, the packages' `Assumptions`).

example (Rh : RaftHttp GF) :
    raftProto (hG := ⟨G, { L₁ with goose_go_local_context := lctx }⟩) Rh =
      raftProto (hG := ⟨G, { L₂ with goose_go_local_context := lctx }⟩) Rh := rfl

example (Rh : RaftHttp GF) :
    raftHttpNet (hG := ⟨G, { L₁ with goose_go_local_context := lctx }⟩) Rh =
      raftHttpNet (hG := ⟨G, { L₂ with goose_go_local_context := lctx }⟩) Rh := rfl

example (γ : SrvRaft) (r : GName) :
    srvNet (hG := ⟨G, { L₁ with goose_go_local_context := lctx }⟩) { γ with reg := r } =
      srvNet (hG := ⟨G, { L₂ with goose_go_local_context := lctx }⟩) γ := rfl

example (on : Bool) (γ : SrvRaft) (i : w64) (D : backend.Data) :
    srvImageM (hG := ⟨G, { L₁ with goose_go_local_context := lctx }⟩) on γ i D =
      srvImageM (hG := ⟨G, { L₂ with goose_go_local_context := lctx }⟩) on γ i D := rfl

end global

end EtcdGrove
end Perennial

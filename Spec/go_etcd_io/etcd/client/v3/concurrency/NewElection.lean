/-
`concurrency.NewElection(s, pfx)` (`client/v3/concurrency/election.go`). Lean-first (no Rocq counterpart); see
`InvElection.lean`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvElection

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI go_etcd_io.etcd.client.v3.concurrency go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

/-- **`NewElection(s, pfx)`**, for a session `s` whose client answers for the prefix `pfx + "/"`
(`isEtcdMutexClient`), and a prefix shorter than `2 ^ 27` bytes (2026-10-30, kept in `isElection`):
an election on that prefix, in its initial state (every field zero). -/
abbrev NewElection.specAt (C : Loc → GoString → IProp GF) : Prop :=
  ∀ (s : Loc) (γ : SessionNames) (client : Loc) (id : w64) (pfx : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency ∗ isSession s γ client id ∗
      C client (pfx ++ go!"/") ∗ ⌜pfx.length < concPfxMax⌝ }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.concurrency.NewElection)) (Val #s)) (Val #pfx))
  {{ (e : Loc), RET #e; isElection e s γ client id (pfx ++ go!"/") C ∗
      electionState e s ElectionSt.init }}

abbrev NewElection.spec : Prop :=
  NewElection.specAt (GF := GF) (hG := hG) isEtcdMutexClient

end spec

end concurrency
end EtcdGrove
end Perennial

/- Lean-first (no Rocq counterpart). I-L, I-B.
`(*consistentIndex).SetBackend(be)` exposing `notCrashed` inside its atomic update (`|NC={⊤ \ ↑ciN, ∅}=>`),
for callers whose commit-invariant guard lender opens a crash-aware invariant (`dataBN`) inside the same AU
(codex-1 #92 7684815474, 7685082831). Plain `consistentIndex.SetBackend.spec` stays unchanged. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.storage

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]

/-- `ci.SetBackend(be)` exposing `notCrashed` inside the linearization-point AU (`⊤ \ ↑ciN`). -/
abbrev consistentIndex.SetBackend.specNC : Prop :=
  ∀ (ci : Loc) (γ : CINames) (P : w64 → w64 → w64 → IProp GF) (b0 be : GoInterface) (rt : w64),
  ⊢ ∀ Φ : val → IProp GF,
    (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗ isCI ci γ P ∗ ciOwner ci b0 ∗ ciRaftTerm γ rt) -∗
    (|NC={⊤ \ ↑ciN, ∅}=> ∃ k : w64, ciIdx γ k ∗ (ciIdx γ (W64 0) ={∅, ⊤ \ ↑ciN}=∗
      (ciOwner ci be -∗ ciRaftTerm γ rt -∗ Φ #()))) -∗
    WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetBackend")) (Val #be)) {{ Φ }}

end spec

end EtcdGrove
end Perennial

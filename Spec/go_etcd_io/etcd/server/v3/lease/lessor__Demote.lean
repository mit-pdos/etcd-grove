/-
`(*lessor).Demote` (`server/lease/lessor.go`). The trust boundary. Lean-first (no Rocq
counterpart); see `Proof/go_etcd_io/etcd/server/v3/lease/InvLessor.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.lease lease

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- `le.Demote()` (write-locked): sets every lease's expiry to `forever`, clears the checkpoint
heap and the expiry notifier, and closes `demotec` if set (and sets it to nil); it touches only
the lessor's memory under its lock, and `demotec`'s close token (`lessorExtra`'s `demoteTie`).
(prove-ps2-lease, 2026-11-21: proved; an axiom until then. At `HasLC.hasLC`, as `Revoke`, for the
channel's close.) (#90 r32, ledger 2026-12-09) The caller's half of the lessor's epoch, if it holds one (`oε`), given
back, and that epoch ended (`epochEnded`: `demotec` is nil, the primacy element persistent). -/
abbrev lease.lessor.Demote.spec : Prop :=
  ∀ (lp : Loc) (γl : GName) (oε : Option Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ lessorInv lp γl ∗ epochHalfO γl oε }}
    (App (Val (lp @!! go.GoType.PointerType lessor.ty @!! go!"Demote")) (Val #()))
  {{ RET #(); epochHalfO γl oε ∗ (∀ ε : Nat, ⌜oε = some ε⌝ -∗ epochEnded γl ε) }}

end spec

end EtcdGrove
end Perennial

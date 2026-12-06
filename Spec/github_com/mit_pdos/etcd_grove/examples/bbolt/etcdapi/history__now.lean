/- Lean-first (no Rocq counterpart).

`history.now()`: the next reading of the round's clock. Over a client's right to record in round `ρ`'s
history (`histView h ρ q`, `Ghost.lean`: the view part of its handle suffices) and any earlier reading `τ0`: the reading `t` is positive, a reading of
the clock (`clkLb (ρ, t)`), and after `τ0`. (The clock does not wrap: the history's time receipts,
`isHist`'s bound.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Proto

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Net
open github_com.anishathalye.porcupine
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- See the file header. -/
abbrev history.now.spec : Prop :=
  ∀ (h : Loc) (ρ : Nat) (q : Qp) (τ0 : Clk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ histView h ρ q ∗ clkLb τ0 }}
    (App (h @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.history.ty @!! go!"now") (Val #()))
  {{ (t : w64), RET #t; histView h ρ q ∗ clkLb ((ρ, t.toNat) : Clk) ∗
      ⌜0 < sint.Z t ∧ clkLt τ0 (ρ, t.toNat)⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial

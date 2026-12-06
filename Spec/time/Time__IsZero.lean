/-
`(*time.Time).IsZero`: proved (`Proof/time/Time__IsZero.lean`) over Perennial's translation of
Go's `Time.IsZero`. Lean-first (no Rocq counterpart); the request path
(`notes/decisions.md`, "The request path").
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI 

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `t.IsZero()`: whether `t` is the zero time, `t.wall = 0 ∧ t.ext = 0` (Perennial's
`Time.IsZero.spec`; S5 stage A, 2026-12-06: `Lease.Remaining` needs a non-zero expiry, ledger); `t`
kept. Unit P1b (2026-10-14). -/
abbrev time.Time.IsZero.spec : Prop :=
  ∀ (p : Loc) (t : _root_.Perennial.time.Time) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ p ↦{dq} t }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.time.Time.ty @!! go!"IsZero")) (Val #()))
  {{ (b : Bool), RET #b; ⌜b = decide (t.wall' = W64 0 ∧ t.ext' = W64 0)⌝ ∗ p ↦{dq} t }}

end spec

end EtcdGrove
end Perennial

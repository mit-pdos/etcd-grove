/-
`embed.parseCompactionRetention(mode, retention)` (`server/embed/etcd.go:928`). (real start-up, 2026-12-24) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/parseCompactionRetention.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Defs
public import Spec.time.ParseDuration
@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`embed.parseCompactionRetention(mode, retention)`**: of a number `n`, `n` revisions or `n` hours; of the text of a
duration (`time.durationText`), that duration. No error. -/
abbrev embed.parseCompactionRetention.spec : Prop :=
  ∀ (mode retention : GoString) (ret : w64),
  ((∃ n : Int, internal.strconv.parseInt retention 10 0 = .ok n ∧ 0 ≤ sint.Z (W64 n) ∧
      (mode = go!"revision" ∧ ret = W64 n ∨ mode = go!"periodic" ∧ ret = W64 n * W64 3600000000000)) ∨
    0 ≤ sint.Z ret ∧ retention = time.durationText (sint.nat ret)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.strconv ∗ isPkgInit (PROP := IProp GF) pkg_id.time ∗ embed.varsInit }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.embed.parseCompactionRetention)) (Val #mode)) (Val #retention))
  {{ RET (PairV #ret #GoInterface.nil); True }}

end spec

end EtcdGrove
end Perennial

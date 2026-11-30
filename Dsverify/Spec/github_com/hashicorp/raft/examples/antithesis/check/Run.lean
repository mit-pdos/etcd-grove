/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `Run(cfg, evs)` (`examples/dsverify/hraft/examples/antithesis/check/check.go`): the check of a
stream of hashicorp raft reports against `RaftBinding.tla`, as TLC with TraceKit's `StreamEvent`
checks it. It returns the verdict the Lean transcription's `run` (`Tla/Check.lean`) gives the stream,
so `ACCEPTED` exactly when `Accepts cfg evs`, and `REJECTED k` / `VIOLATED k names` otherwise.

The premise: `run cfg evs = .ok v` (no evaluation error: where TLC would stop with one, the Go
panics, which a triple's postcondition does not describe); `Stream.Bounded evs` and `Config.Bounded
cfg` (`Rep.lean`: they keep `Run`'s states within the budget `State.Within`, which every action's
premise `State.BoundedFor` asks for). The configuration and the stream are read, not written.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.SpecVocab

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

/-- See the file header. -/
abbrev Run.spec : Prop :=
  ∀ (cp : Loc) (cfg : Config) (sl : GoSlice) (evs : List Event) (v : Verdict),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      configRO cp cfg ∗
      eventsRO sl evs ∗
      ⌜Config.Bounded cfg ∧ Stream.Bounded evs ∧ run cfg evs = .ok v⌝ }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.Run)) (Val #cp)) (Val #sl))
  {{ (r : G.Verdict), RET #r; verdictRO r v }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.tracedLogs.StoreLog`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.StoreDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

open github_com.hashicorp.raft.examples.antithesis.tracer
open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (StableOp LogOp StableAbs LogAbs isStableStore isLogStore storeN logPtr getLogPost isNotFoundErr Log)
open github_com.hashicorp.raft.proto (RLog)

/-- `s.StoreLog(l)`: `StoreLogs` of the one entry (so at an index below `2^64 - 1`, `StoreLogs`' bound; raft's
contract asks only `first < 2^64` of `StoreLog`, which raft never calls). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.tracedLogs.StoreLog.spec : Prop :=
  ∀ (s : Loc) (tc : TracerCtx GF) (x : GoInterfaceOk) (own : LogAbs → IProp GF) (Wl Ar Cl : LogOp → IProp GF) (p : Loc) (first : Nat) (e : github_com.hashicorp.raft.proto.Entry),
  ⊢ ∀ Φ : val → IProp GF,
    iprop(isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTLogs s tc x own Wl Ar Cl ∗ ⌜1 ≤ first ∧ first + 1 < 2 ^ 64⌝ ∗ logPtr p first e ∗
      Wl (.store first [e])) -∗
    (Wl (.store first [e]) -∗ |NC={⊤ \ ↑storeN,∅}=> ▷ ∃ A, own A ∗
      (own (A.store first [e]) ∗ Ar (.store first [e]) ={∅,⊤ \ ↑storeN}=∗ Cl (.store first [e]) ∗ Φ #interface.nil)) -∗
    WP (App (Val (s @!! go.GoType.PointerType tracedLogs.ty @!! go!"StoreLog")) (Val #p)) {{ Φ }}

end spec

end Perennial

/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.tracedLogs.StoreLogs`'s spec.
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

/-- `s.StoreLogs(logs)`: a non-empty append reported first (the caller's `logWriteLaw`, which arms it), then
made by the store, raft's commit taking the armed token and giving back the made token (`isLogStoreH`'s
clause); an empty one is passed through, with an armed token of the caller's (raft makes none). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.tracedLogs.StoreLogs.spec : Prop :=
  ∀ (s : Loc) (tc : TracerCtx GF) (x : GoInterfaceOk) (own : LogAbs → IProp GF) (Wl Ar Cl : LogOp → IProp GF) (sl : GoSlice) (dq : DFrac) (ptrs : List Loc) (first : Nat) (es : RLog),
  ⊢ ∀ Φ : val → IProp GF,
    iprop(isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTLogs s tc x own Wl Ar Cl ∗
      ⌜1 ≤ first ∧ ptrs.length = es.length ∧ first + es.length < 2 ^ 64⌝ ∗ sl ↦*{dq} ptrs ∗
      ([∗list] k ↦ p ∈ ptrs, ∃ e, ⌜es[k]? = some e⌝ ∗ logPtr p (first + k) e) ∗
      Wl (.store first es) ∗ (⌜es = []⌝ -∗ Ar (.store first es))) -∗
    (Wl (.store first es) -∗ |NC={⊤ \ ↑storeN,∅}=> ▷ ∃ A, own A ∗
      (own (A.store first es) ∗ Ar (.store first es) ={∅,⊤ \ ↑storeN}=∗
        Cl (.store first es) ∗ (sl ↦*{dq} ptrs -∗ Φ #interface.nil))) -∗
    WP (App (Val (s @!! go.GoType.PointerType tracedLogs.ty @!! go!"StoreLogs")) (Val #sl)) {{ Φ }}

end spec

end Perennial

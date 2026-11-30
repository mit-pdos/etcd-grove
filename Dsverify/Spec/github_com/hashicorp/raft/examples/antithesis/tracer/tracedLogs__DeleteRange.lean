/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ls): `tracer.tracedLogs.DeleteRange`'s spec.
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
open github_com.hashicorp.raft (logPeek StableOp LogOp StableAbs LogAbs isStableStore isLogStore storeN logPtr getLogPost isNotFoundErr Log)
open github_com.hashicorp.raft.proto (RLog)

/-- `s.DeleteRange(min, max)`: reported first (the caller's `logDelLaw`, which arms it), with the store's
`FirstIndex()` and, raft attached and the delete reaching the store's `LastIndex()` (read with the caller's
peek), raft's commit index; then made by the store, raft's commit taking the armed token and giving back the
made token (`isLogStoreH`'s clause, the reader's token lent for the reads). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.tracedLogs.DeleteRange.spec : Prop :=
  ∀ (s : Loc) (tc : TracerCtx GF) (x : GoInterfaceOk) (own : LogAbs → IProp GF) (Wl Ar Cl : LogOp → IProp GF) (main : Bool) (mn mx : w64) (tid : Nat),
  ⊢ ∀ Φ : val → IProp GF,
    iprop(isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTLogs s tc x own Wl Ar Cl ∗
      ⌜uint.nat mx < 2 ^ 64 - 1⌝ ∗ rtok tid ∗ □ logPeek own ∗ Wl (.del main (uint.nat mn) (uint.nat mx))) -∗
    (Wl (.del main (uint.nat mn) (uint.nat mx)) -∗ |NC={⊤ \ ↑storeN,∅}=> ▷ ∃ A, own A ∗
      (∀ hi' : w64, own (A.delete (uint.nat mn) (uint.nat mx) hi') ∗ Ar (.del main (uint.nat mn) (uint.nat mx))
        ={∅,⊤ \ ↑storeN}=∗ Cl (.del main (uint.nat mn) (uint.nat mx)) ∗ (rtok tid -∗ Φ #interface.nil))) -∗
    WP (App (App (Val (s @!! go.GoType.PointerType tracedLogs.ty @!! go!"DeleteRange")) (Val #mn)) (Val #mx)) {{ Φ }}

end spec

end Perennial

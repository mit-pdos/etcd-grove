/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.tracedStable.SetUint64`'s spec.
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

/-- `s.SetUint64(key, v)`: as `Set` (the boot's term rewrite, before `Attach`, not waiting for it). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.tracedStable.SetUint64.spec : Prop :=
  ∀ (s : Loc) (tc : TracerCtx GF) (x : GoInterfaceOk) (own : StableAbs → IProp GF) (Ws Wb Ar Cl : StableOp → IProp GF) (key : GoSlice) (kb : List w8) (v : w64),
  ⊢ ∀ Φ : val → IProp GF,
    iprop(isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTStable s tc x own Ws Wb Ar Cl ∗ key ↦*□ kb ∗ Ws (.setU kb v)) -∗
    (Wb (.setU kb v) -∗ |NC={⊤ \ ↑storeN,∅}=> ▷ ∃ st, own st ∗
      (own { st with ints := st.ints.insert kb v } ∗ Ar (.setU kb v) ={∅,⊤ \ ↑storeN}=∗
        Cl (.setU kb v) ∗ Φ #interface.nil)) -∗
    WP (App (App (Val (s @!! go.GoType.PointerType tracedStable.ty @!! go!"SetUint64")) (Val #key)) (Val #v)) {{ Φ }}

end spec

end Perennial

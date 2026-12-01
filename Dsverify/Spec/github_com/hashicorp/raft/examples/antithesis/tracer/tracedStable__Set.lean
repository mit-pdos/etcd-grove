/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.tracedStable.Set`'s spec.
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

/-- `s.Set(key, val)`: the write reported first (the caller's `stWriteLaw`, which arms it), then made by the
store, raft's commit taking the armed token and giving back the made token (`isStableStoreH`'s clause). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.tracedStable.Set.spec : Prop :=
  ∀ (s : Loc) (tc : TracerCtx GF) (x : GoInterfaceOk) (own : StableAbs → IProp GF) (Ws Wb Ar Cl : StableOp → IProp GF) (key vs : GoSlice) (kb vb : List w8),
  ⊢ ∀ Φ : val → IProp GF,
    iprop(isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTStable s tc x own Ws Wb Ar Cl ∗ key ↦*□ kb ∗ vs ↦*□ vb ∗ Ws (.set kb vb)) -∗
    (Wb (.set kb vb) -∗ |NC={⊤ \ ↑storeN,∅}=> ▷ ∃ st, own st ∗
      (own { st with bytes := st.bytes.insert kb vb } ∗ Ar (.set kb vb) ={∅,⊤ \ ↑storeN}=∗
        Cl (.set kb vb) ∗ Φ #interface.nil)) -∗
    WP (App (App (Val (s @!! go.GoType.PointerType tracedStable.ty @!! go!"Set")) (Val #key)) (Val #vs)) {{ Φ }}

end spec

end Perennial

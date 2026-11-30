/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.tracedStable.Get`'s spec.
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

/-- `s.Get(key)`: the store's (`isStableStoreH`'s clause, passed through). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.tracedStable.Get.spec : Prop :=
  ∀ (s : Loc) (tc : TracerCtx GF) (x : GoInterfaceOk) (own : StableAbs → IProp GF) (Ws Wb Ar Cl : StableOp → IProp GF) (key : GoSlice) (kb : List w8) (tid : Nat),
  ⊢ ∀ Φ : val → IProp GF,
    iprop(isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTStable s tc x own Ws Wb Ar Cl ∗ key ↦*□ kb ∗ rtok tid) -∗
    (|NC={⊤ \ ↑storeN,∅}=> ▷ ∃ st, own st ∗
      (own st ={∅,⊤ \ ↑storeN}=∗ rtok tid -∗
        ((∀ vb, ⌜st.bytes.lookup kb = some vb⌝ -∗ ∀ sl : GoSlice, sl ↦*□ vb -∗ Φ (PairV #sl #interface.nil)) ∧
         (⌜∀ vb, st.bytes.lookup kb = some vb → vb = []⌝ -∗
            ∀ err : GoInterface, isNotFoundErr err -∗ Φ (PairV #(Perennial.zero_val GoSlice) #err))))) -∗
    WP (App (Val (s @!! go.GoType.PointerType tracedStable.ty @!! go!"Get")) (Val #key)) {{ Φ }}

end spec

end Perennial

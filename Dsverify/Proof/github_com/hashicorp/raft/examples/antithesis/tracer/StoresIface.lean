/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty).

**The traced stable store meets raft's store contract with the image hooks' tokens** (`iface/StoresH.lean`'s
`isStableStoreH`), over the kit's store (`isStableStore`): `tst_isStableStoreH`, from the specs of its
methods (hypotheses, which the linking module passes) and the caller's laws held by `isTStable` (`syncLaw`,
`stWriteLaw`: the report of each write, which arms it).

(The traced log store's `DeleteRange` is not proved: its `FirstIndex`/`LastIndex` reads need a reader's
thread token and an atomic read of the store, which raft's `DeleteRange` clause does not lend;
`notes/hraft-antithesis-h2-refinement.md` §8, "Helper ty".)
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedStable__Get
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedStable__GetUint64
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedStable__Set
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedStable__SetUint64

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (StableOp StableAbs isStableStoreH)

section results
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

/-- **The traced stable store `s` is a stable store with the image hooks' tokens** `Ar`/`Cl`. -/
theorem tst_isStableStoreH
    (wp_GetUint64 : tracedStable.GetUint64.spec (GF := GF))
    (wp_SetUint64 : tracedStable.SetUint64.spec (GF := GF))
    (wp_Get : tracedStable.Get.spec (GF := GF))
    (wp_Set : tracedStable.Set.spec (GF := GF))
    (s : Loc) (tc : TracerCtx GF) (x : GoInterfaceOk) (own : StableAbs → IProp GF)
    (Ws Ar Cl : StableOp → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗
      isTStable s tc x own Ws Ar Cl ⊢
      isStableStoreH (interface.mk (go.GoType.PointerType tracedStable.ty) #s) own Ws Ar Cl := by
  iintro ⟨#Hpkg, #Hts⟩
  unfold isStableStoreH
  isplitr
  · iintro !> %key %kb %tid %Φ Hk Htok HAU
    iapply (wp_GetUint64 s tc x own Ws Ar Cl key kb tid) $$ %Φ [Hk Htok] HAU
    iframe Hpkg Hts Hk Htok
  isplitr
  · iintro !> %key %kb %v %Φ Hk HW HAU
    iapply (wp_SetUint64 s tc x own Ws Ar Cl key kb v) $$ %Φ [Hk HW] HAU
    iframe Hpkg Hts Hk HW
  isplitr
  · iintro !> %key %kb %tid %Φ Hk Htok HAU
    iapply (wp_Get s tc x own Ws Ar Cl key kb tid) $$ %Φ [Hk Htok] HAU
    iframe Hpkg Hts Hk Htok
  · iintro !> %key %vs %kb %vb %Φ Hk Hv HW HAU
    iapply (wp_Set s tc x own Ws Ar Cl key vs kb vb) $$ %Φ [Hk Hv HW] HAU
    iframe Hpkg Hts Hk Hv HW

end results

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial

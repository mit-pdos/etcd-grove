/-
**`neverNoSpace` at the members' specs** (#89, 2026-12-24; `NoSpaceSpec.lean`): the `Range`, `DeleteRange` and `Compact`
specs of a member in its auth mode weaken to themselves, never answered with the no-space text; and what a handler shows
of its error for it. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.NoSpaceSpec
public import Proof.go_etcd_io.etcd.client.v3.KVServiceOn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section handler
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **An error whose description is not the no-space one** meets the caller's error outcome at the others. -/
theorem handlerErrOut_butNoSpace (Ψe : GoString → IProp GF) (err : GoInterface) :
    □ (∀ d, butNoSpace Ψe d) ⊢
      (∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs err m ∗ ⌜m ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc⌝) -∗
      handlerErrOut Ψe err := by
  iintro #H ⟨%m, #Hd, %hm⟩
  unfold handlerErrOut
  iexists m
  iframe Hd
  iintro -
  iapply H $$ %m %hm

theorem grpcSpecAt_never {Req Rep : ProtoMsg GF} (Spec : GrpcSpecMd Req Rep) (ci : GoInterfaceOk) (m : Req.M)
    (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) :
    grpcSpecAt (GF := GF) (neverNoSpace Spec) ci m Φ Ψe ⊢ grpcSpecAt Spec ci m Φ (butNoSpace Ψe) := .rfl

theorem grpcSpecMd_never {Req Rep : ProtoMsg GF} (Spec : GrpcSpec Req Rep) : ∀ md m Φ Ψe,
    GrpcSpec.md (GF := GF) Spec md m Φ Ψe ⊢ neverNoSpace (GrpcSpec.md Spec) md m Φ Ψe := by
  intro md m Φ Ψe
  unfold neverNoSpace GrpcSpec.md
  iintro ⟨H, H1⟩
  iframe H
  iapply butNoSpace_all $$ H1

theorem etcdDeleteSpecMWl_never (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (wl : Option KVWl)
    (cid mid : w64) : ∀ md o Φ Ψe,
    etcdDeleteSpecMWl on T E ρ wl cid mid md o Φ Ψe ⊢ neverNoSpace (etcdDeleteSpecMWl on T E ρ wl cid mid) md o Φ Ψe := by
  intro md o Φ Ψe
  unfold neverNoSpace etcdDeleteSpecMWl etcdDeleteSpecM etcdDeleteSpecMW
  iintro ⟨Hw, H1, H⟩
  iframe Hw H
  iapply butNoSpace_all $$ H1

theorem etcdRangeSpecM_never (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    ∀ md o Φ Ψe,
    etcdRangeSpecM on T E γr cid mid md o Φ Ψe ⊢ neverNoSpace (etcdRangeSpecM on T E γr cid mid) md o Φ Ψe := by
  intro md o Φ Ψe
  unfold neverNoSpace etcdRangeSpecM etcdRangeSpecMW
  iintro ⟨%c, %F, %Q, %n, H1, H2, H3, H4, H5, #H6, H7, H8⟩
  iexists c, F, Q, n
  iframe H1 H2 H3 H4 H8
  isplitl [H5]
  · iintro %h
    ihave #H := H5 $$ %h
    iintro !> %d %hd -
    iapply H $$ %d %hd
  isplitr
  · iintro !> %d %h1 %h2 %h3 H -
    iapply H6 $$ %d %h1 %h2 %h3 H
  isplit
  · icases H7 with ⟨H7, -⟩
    iintro H -
    iapply H7 $$ H
  · icases H7 with ⟨-, H7⟩
    iintro H -
    iapply H7 $$ H

end handler

end client
end EtcdGrove
end Perennial

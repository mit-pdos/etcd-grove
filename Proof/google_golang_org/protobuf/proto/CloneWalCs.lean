/-
The proof of `Spec/google_golang_org/protobuf/proto/CloneWalCs.lean`, over the protobuf model's code
(#37 crash line, 2026-12-04; until then a proposed hypothesis of `recoverSnapshot`'s proof): `Clone`
dispatches through `modelOf` (`proto.modelOfTyped`) to raftpb `ConfState`'s `PbModelClone`, which merges
the conf state into a fresh `ConfState{}`. The WAL record's frozen conf state is raft's content form at
`DFrac.discard` (`walCsRoC_csPtsCC`, at `c.toCSC`, which is `c.csc`), so the clone is decoded at the same
content (`csDecSt`), frozen into its hidden-field invariant (`csDecSt_freeze`, its unknown fields valid by
the source's `pbMsg`: `walCsHidden_uf`): owned, `AutoLeave` not claimed set. As `proto.CloneConfState`'s
proof, at the content form. Linked in `ProtoWalSnapLinked.lean`.
-/
module

public import Spec.google_golang_org.protobuf.proto.CloneWalCs
public import Spec.google_golang_org.protobuf.proto.modelOfTyped
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelClone
public import Proof.go_etcd_io.raft.v3.PbMsgDec
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotEnc

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem proto.CloneWalCs.wp_proof
    (wp_modelOf : proto.modelOfTyped.spec (GF := GF) (hG := hG))
    (wp_Clone : raftpb.ConfState.PbModelClone.spec (GF := GF) (hG := hG)) :
    proto.CloneWalCs.spec (GF := GF) (hG := hG) := by
  have hT : go.typeSetContains (go.GoType.PointerType raftpb.ConfState.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by go_type_set
  have hM : go.typeSetContains (go.GoType.PointerType raftpb.ConfState.ty)
      google_golang_org.protobuf.proto.Message.ty = true := by go_type_set
  intro p c
  wp_start as #Hc
  have hu : walCsRoC (GF := GF) p c ⊢ ⌜ufWire csSchema c.uf⌝ := by
    unfold walCsRoC
    iintro ⟨%sv, %sl, %so, %sn, %pa, -, -, -, -, -, -, -, -, -, -, -, Hh⟩
    iapply walCsHidden_uf $$ Hh
  have hcc : walCsRoC (GF := GF) p c ⊢ csPtsCC p DFrac.discard c.csc false :=
    walCsRoC_csPtsCC p c
  ihave %Hu := hu $$ Hc
  ihave Hcc := hcc $$ Hc
  ihave %Hpn := csPtsCC_ne_null p DFrac.discard c.csc false $$ Hcc
  wp_auto
  wp_apply (wp_modelOf _ _ hT)
  wp_apply (wp_Clone p DFrac.discard c.csc false) $$ [Hcc] as %i Hi
  · iright; iexact Hcc
  simp only [Hpn, ↓reduceIte]
  icases Hi with ⟨%l', %hi, Hdec, -⟩
  subst hi
  imod csDecSt_freeze l' c.csc Hu ⊤ $$ Hdec with Hown
  wp_auto
  simp only [hM, ↓reduceIte]
  wp_auto
  iapply HΦ
  iexact Hown

end proof

end EtcdGrove
end Perennial

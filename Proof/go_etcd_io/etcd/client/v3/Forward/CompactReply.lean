/- Preserve a decoded Compact response for forwarding. This checks a
   candidate receiver, without a second registration for the Go type. -/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVRest
public import Proof.go_etcd_io.etcd.client.v3.KVRespCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreeze
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderIntro

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.Forward
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb go_etcd_io.etcd.api.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions]

def wireHdr (h : HdrM) : HdrC := ⟨h.clusterId, h.memberId, h.revision, h.raftTerm, h.leaderId, []⟩

theorem treeWp_frozenHdr (h : HdrM) (Φ : val → IProp GF) :
    (∀ p : Loc, hdrRoC p (wireHdr h) -∗ Φ #p) ⊢ treeWp (hdrTree h) Φ := by
  iintro H
  unfold hdrTree
  iapply (treeWp_ptr_fupd (V := etcdserverpb.ResponseHeader))
  simp only [treeWp, treeWpL, isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  isplitr; · ipureintro; trivial
  isplitr; · ipureintro; trivial
  isplitr; · ipureintro; trivial
  isplitr; · ipureintro; trivial
  isplitr; · ipureintro; trivial
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imod hdrRoC_intro p _ rfl ⊤ $$ Hp with Hh
  imodintro
  iapply H
  iExactEq Hh; rfl

/-- Compact consumers only need a read-only header. Freezing at decode
also supports forwarding the entire reply, without splitting ownership. -/
def proxyCompactResponseT : ProtoMsgT GF := { pbCompactionResponseU with }

omit [go_etcd_io.etcd.client.v3.Assumptions] in
theorem compactReply (l : Loc) (m : CompactRespM) :
    (proxyCompactResponseT (GF := GF)).recv l m ⊢
      compactRespMsg l m ∗ pbCompactionResponse.send l m := by
  change compactRespMsgU (GF := GF) l m ⊢ compactRespMsg l m ∗ compactRespSend l m
  iintro #H
  isplitr
  · iapply compactRespMsgU_msg; iexact H
  unfold compactRespSend
  iunfold compactRespMsgU at H
  isimp only [pbCompactRespC_roC] at H
  iexact H

theorem proxyCompactResponseT_repSat : (proxyCompactResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.CompactionResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.CompactionResponse etcdserverpb.CompactionResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.CompactionResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.CompactionResponse etcdserverpb.CompactionResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro (m : CompactRespM)
    simp only [proxyCompactResponseT, pbCompactionResponseU, pbCompactionResponse, compactRespMsgU, pbCompactRespC_roC, compactRespRoC]
    iintro ⟨%c, ⟨%H, -⟩, -⟩
    exact absurd rfl H
  intro ls l m
  simp only [proxyCompactResponseT, pbCompactionResponseU, pbCompactionResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.CompactionResponse)
    (ty := etcdserverpb.CompactionResponse.ty) l x0)
  simp only [compactRespTree, treeWp, treeWpL]
  iapply treeWp_frozenHdr
  iintro %h Hh
  isplitr
  · ipureintro; exact isPanic_intoVal h
  try simp only [isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  imod compactRespMsgU_of_lit (fun l c => compactRespOwnC_freeze l c ⊤)
    l _ (wireHdr m.hdr) (DFrac.own 1) [] ufWire.nil $$ [Hl Hh] with Hr
  · iframe Hl
    isplitl [Hh]
    · simp only [optHdr]; iexact Hh
    iapply ownSlice_nil
  imodintro
  iframe Hs
  iExactEq Hr; rfl


end Perennial.EtcdGrove.Forward

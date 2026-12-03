/-
The proof of `Spec/google_golang_org/protobuf/proto/modelMarshalLease.lean`: the size pass
(`PbModelSize(false)`) returns the encoding's length `n`; if `b` does not fit it, a fresh slice of
capacity `growcap(cap(b), len(b)+n)` gets `b`'s bytes by `copy`; the append (`PbModelAppend`) appends
the encoding; the required-field check returns `true` (`PbModelIsInit`). As
`proto.modelMarshalCachedRecord`.
-/
module

public import Spec.google_golang_org.protobuf.proto.modelMarshalLease
public import Spec.google_golang_org.protobuf.proto.growcap
public import Spec.go_etcd_io.etcd.server.v3.lease.leasepb.Lease__PbModelSize
public import Spec.go_etcd_io.etcd.server.v3.lease.leasepb.Lease__PbModelAppend
public import Spec.go_etcd_io.etcd.server.v3.lease.leasepb.Lease__PbModelIsInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.server.v3.lease.leasepb.Assumptions]

set_option goose.wp.extras true

theorem proto.modelMarshalLease.wp_proof
    (wp_growcap : proto.growcap.spec (GF := GF) (hG := hG))
    (wp_Size : leasepb.Lease.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : leasepb.Lease.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : leasepb.Lease.PbModelIsInit.spec (GF := GF) (hG := hG)) :
    proto.modelMarshalLease.spec (GF := GF) (hG := hG) := by
  intro o l v b xs hU hP hUf hxs
  wp_start as ⟨Hl, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  have hel := lease.leaseEnc_length_le v.ID' v.TTL' v.RemainingTTL'
  wp_auto
  simp only [hU]
  wp_apply (wp_Size l v false hUf) $$ [$Hat $Hl] as %n ⟨Hl, %Hn⟩
  icases Hl with ⟨%sc, Hl⟩
  have hn := Hn rfl
  by_cases hg : sint.Z b.cap < sint.Z (b.len + n)
  · rw [decide_eq_true hg]
    wp_auto
    wp_apply (wp_growcap b.cap (b.len + n) (by word) hg) as %nc %Hnc
    wp_apply (wp_slice_make3 (V := w8) b.len nc ⟨Hwf.1, by word⟩) as %nb ⟨Hnb, Hnbcap, %Hnbc⟩
    wp_apply wp_slice_copy nb _ b xs (DFrac.own 1) $$ [$Hnb $Hb] as %k ⟨-, Hnb, Hb⟩
    have hx : List.take (List.replicate (sint.nat b.len) (zero_val w8)).length xs ++
        List.drop xs.length (List.replicate (sint.nat b.len) (zero_val w8)) = xs := by
      rw [List.length_replicate, ← Hlen.1]; simp
    rw [hx]
    wp_apply (wp_Append l (DFrac.own 1) _ nb xs true (by simpa using hUf)) $$ [$Hl $Hnb $Hnbcap]
      as %b' ⟨Hl, Hb', Hcap', -⟩
    simp only [hP]
    wp_auto
    wp_apply wp_IsInit
    try wp_auto
    iapply HΦ
    iframe
  · rw [decide_eq_false hg]
    wp_auto
    wp_apply (wp_Append l (DFrac.own 1) _ b xs true (by simpa using hUf)) $$ [$Hl $Hb $Hcap]
      as %b' ⟨Hl, Hb', Hcap', -⟩
    simp only [hP]
    wp_auto
    wp_apply wp_IsInit
    try wp_auto
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial

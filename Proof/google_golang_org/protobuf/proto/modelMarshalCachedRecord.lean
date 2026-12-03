/-
The proof of `Spec/google_golang_org/protobuf/proto/modelMarshalCachedRecord.lean`: the size pass
(`PbModelSize(true)`) returns some `n`; if `b` does not fit it, a fresh slice of capacity
`growcap(cap(b), len(b)+n)` (at least `len(b)+n > len(b)`, `proto.growcap`) gets `b`'s bytes by `copy`,
and `b`, only read, is given back; the append (`PbModelAppend`) keeps the slice it appends to
(`sliceKeep`): in place, the result is in that slice's array with its capacity. The required-field
check returns `true` (`PbModelIsInit`).
-/
module

public import Spec.google_golang_org.protobuf.proto.modelMarshalCachedRecord
public import Spec.google_golang_org.protobuf.proto.growcap
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__PbModelSize
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__PbModelAppend
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__PbModelIsInit
public import GeneratedProof.google_golang_org.protobuf.proto

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open WalEnc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

set_option goose.wp.extras true

theorem proto.modelMarshalCachedRecord.wp_proof
    (wp_growcap : proto.growcap.spec (GF := GF) (hG := hG))
    (wp_Size : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelAppend.spec
      (GF := GF) (hG := hG))
    (wp_IsInit : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelIsInit.spec
      (GF := GF) (hG := hG)) :
    proto.modelMarshalCachedRecord.spec (GF := GF) (hG := hG) := by
  intro l c b xs hsz
  wp_start as ⟨#Hro, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_Size l c true false) $$ [$Hat $Hro] as %n ⟨-, -⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  by_cases hg : sint.Z b.cap < sint.Z (b.len + n)
  · rw [decide_eq_true hg]
    wp_auto
    wp_apply (wp_growcap b.cap (b.len + n) (by omega) hg) as %nc %Hnc
    wp_apply (wp_slice_make3 (V := w8) b.len nc ⟨Hwf.1, by omega⟩) as %nb ⟨Hnb, Hnbcap, %Hnbc⟩
    wp_apply wp_slice_copy nb _ b xs (DFrac.own 1) $$ [$Hnb $Hb] as %k ⟨-, Hnb, Hb⟩
    have hx : List.take (List.replicate (sint.nat b.len) (zero_val w8)).length xs ++
        List.drop xs.length (List.replicate (sint.nat b.len) (zero_val w8)) = xs := by
      rw [List.length_replicate, ← Hlen.1]; simp
    rw [hx]
    wp_apply wp_Append $$ [$Hro $Hnb $Hnbcap] as %b' ⟨Hb', Hcap', -⟩
    wp_apply wp_IsInit
    iapply HΦ
    iframe
    iright
    iexists xs
    iframe
  · rw [decide_eq_false hg]
    wp_auto
    wp_apply wp_Append $$ [$Hro $Hb $Hcap] as %b' ⟨Hb', Hcap', Hk⟩
    wp_apply wp_IsInit
    iapply HΦ
    iframe
    iapply sliceKeep_ptr $$ Hk

end proof

end EtcdGrove
end Perennial

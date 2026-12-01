/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/marshalWALMetadata.lean`: an empty slice, the
tag `0x08` (`varintEnc (1*8)`), `id`'s varint (`walMetaAppendVarint`), the tag `0x10` (`varintEnc
(2*8)`), `cid`'s varint. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.marshalWALMetadata
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.walMetaAppendVarint

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- `walMetaEnc` as the bytes `marshalWALMetadata` appends: `0x08`, `id`'s varint, `0x10`, `cid`'s. -/
theorem walMetaEnc_bytes [GooseExts] (id cid : w64) :
    walMetaEnc id cid = [W8 8] ++ varintEnc (uint.nat id) ++ [W8 16] ++ varintEnc (uint.nat cid) := by
  unfold walMetaEnc WalEnc.optVarintField
  rw [Wire.varintEnc_lt128 (by decide : 1 * 8 < 128), Wire.varintEnc_lt128 (by decide : 2 * 8 < 128)]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem marshalWALMetadata.wp_proof
    (hApp : walMetaAppendVarint.spec (GF := GF) (hG := hG)) :
    marshalWALMetadata.spec (GF := GF) (hG := hG) := by
  intro id cid
  wp_start
  wp_auto
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (W64 22) (by decide)) as %sl ⟨Hs, Hcap, -⟩
  simp only [List.replicate_zero]
  try wp_auto
  wp_apply wp_slice_literal (V := w8) [_]
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hs $Hcap $Hlit] as %s1 ⟨Hs, Hcap, -⟩
  try wp_auto
  wp_apply (hApp s1 _ id) $$ [Hs Hcap] as %s2 ⟨Hs, Hcap⟩
  · iframe; try iframe #
  try wp_auto
  wp_apply wp_slice_literal (V := w8) [_]
  isplitr
  · ipureintro; rfl
  iintro %lit2 ⟨Hlit2, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hs $Hcap $Hlit2] as %s3 ⟨Hs, Hcap, -⟩
  try wp_auto
  wp_apply (hApp s3 _ cid) $$ [Hs Hcap] as %s4 ⟨Hs, Hcap⟩
  · iframe; try iframe #
  try wp_auto
  iapply HΦ
  rw [walMetaEnc_bytes]
  simp only [List.nil_append]
  iframe

end proof

end EtcdGrove
end Perennial

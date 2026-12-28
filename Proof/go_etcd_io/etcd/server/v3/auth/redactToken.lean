/- The auth store logs the first twelve hex digits of a SHA-256 digest. -/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.redactToken
public import Spec.encoding.hex.EncodeToString
public import Perennial.Proof.crypto.sha256.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- Over Perennial's SHA-256 extension with no filter (every hash step allowed, collisions included): the
only fact used of a hash is its length. Until 2026-12-28 a trust-boundary axiom. -/
theorem auth.redactToken.wp_proof [HasExt (sha256Ext sha256NoFilter)]
    (wp_hex : encoding.hex.EncodeToString.spec (GF := GF)) :
    auth.redactToken.spec (GF := GF) (hG := hG) := by
  haveI : HasSha256 sha256NoFilter := ⟨inferInstance⟩
  intro token
  wp_start
  try wp_auto
  wp_apply wp_string_to_bytes token as %sl ⟨Hsl, -⟩
  wp_apply (_root_.Perennial.crypto.sha256.wp_Sum256 sl token (DFrac.own 1)) $$ [Hsl] as %digest ⟨-, Hhash⟩
  · iframe
  ihave %hlen := crypto.sha256.is_hash_len _ _ $$ Hhash
  try wp_auto
  ihave Hsum := slice_array (V := w8) sum_ptr 32 digest (by omega) $$ sum
  simp only [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0,
    show W64 32 - W64 0 = W64 32 from rfl]
  wp_apply (wp_hex _ digest.arr (DFrac.own 1) (by omega)) $$ [Hsum] as Hsum
  · iframe
  try wp_auto
  rw [encoding.hex.length_encoded, hlen]
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/computeMemberID.lean`: the URL strings
(`StringSlice`, one URL), `sort.Strings` (one string), `strings.Join` (the string), the token appended,
`sha1.Sum`, `binary.BigEndian.Uint64` of its first 8 bytes. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.computeMemberIDOne
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLs__StringSlicePlain
public import Spec.encoding.binary.bigEndian__Uint64
public import Perennial.Spec.sort.Strings
public import Perennial.Spec.strings.Join
public import Perennial.Spec.crypto.sha1.Sum
public import Spec.crypto.fips140.Enabled
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.HashBytes

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

theorem combine_append_single (xs : List w8) (b : w8) :
    LittleEndian.combine (xs ++ [b]) = LittleEndian.combine xs + 256 ^ xs.length * b.toNat := by
  induction xs with
  | nil => simp [LittleEndian.combine]
  | cons x xs ih =>
    simp only [List.cons_append, LittleEndian.combine, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ xs.length)]
    generalize 256 ^ xs.length = P
    omega

theorem foldl_be (l : List w8) (a : Nat) :
    l.foldl (fun acc b => acc * 256 + b.toNat) a = a * 256 ^ l.length + LittleEndian.combine l.reverse := by
  induction l generalizing a with
  | nil => simp [LittleEndian.combine]
  | cons b l ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, combine_append_single, List.length_reverse,
      List.length_cons, Nat.pow_succ]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256 (256 ^ l.length),
      Nat.mul_comm (BitVec.toNat b) (256 ^ l.length)]
    generalize 256 ^ l.length = P
    omega

theorem foldl_int_cast (l : List w8) (a : Nat) :
    l.foldl (fun (acc : Int) b => acc * 256 + (b.toNat : Int)) (a : Int) =
      ((l.foldl (fun acc b => acc * 256 + b.toNat) a : Nat) : Int) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih]
    congr 1

/-- `binary.BigEndian.Uint64`'s value of bytes is their big-endian value, `memberIdOf`'s fold. -/
theorem beToU64_eq_fold (bs : List w8) :
    beToU64 bs = W64 (bs.foldl (fun acc b => acc * 256 + b.toNat) 0) := by
  unfold beToU64
  rw [leToU64_unseal]
  unfold leToU64Def
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, foldl_int_cast, foldl_be]
  simp [W64]

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

theorem membership.computeMemberID.wp_proofOne
    [go_etcd_io.etcd.client.pkg.v3.types.Assumptions] [_root_.Perennial.sort.Assumptions]
    [_root_.Perennial.strings.Assumptions] [_root_.Perennial.crypto.sha1.Assumptions]
    [encoding.binary.Assumptions]
    (hSS : types.URLs.StringSlicePlain.spec (GF := GF) (hG := hG))
    (hSort : _root_.Perennial.sort.Strings.spec (GF := GF) (hG := hG))
    (hJoin : _root_.Perennial.strings.Join.spec (GF := GF) (hG := hG))
    (hSum : _root_.Perennial.crypto.sha1.Sum.spec (GF := GF) (hG := hG))
    (hU64 : binary.bigEndian.Uint64.spec (GF := GF) (hG := hG))
    (hEn : crypto.fips140.Enabled.spec (GF := GF) (hG := hG)) :
    membership.computeMemberID.specOne (GF := GF) (hG := hG) := by
  intro sl u token hfips hplain hlen
  wp_start as #Hsl
  wp_auto
  wp_apply (hSS peerURLs_ptr (DFrac.own 1) sl [u]) $$ [peerURLs] as %out %ss ⟨peerURLs, Hout, %Hss⟩
  · iframe; iframe #
  wp_apply (hSort out ss) $$ [Hout] as %ss' ⟨Hout, %Hperm, %Hsorted⟩
  · iframe; ipureintro; simp [Hss.1]
  have hss : ss = [go!"http://" ++ u.Host'] := by
    obtain ⟨hl, hget⟩ := Hss
    have h0 := hget 0 u rfl hplain
    match ss, hl, h0 with
    | [x], _, h0 => simp at h0; simp [h0]
  rw [hss] at Hperm
  have hss' : ss' = [go!"http://" ++ u.Host'] := List.perm_singleton.1 Hperm.symm
  subst hss'
  wp_apply (hJoin out _ (DFrac.own 1) []) $$ [Hout] as Hout
  · iframe
    ipureintro
    simpa [List.intercalate] using hlen
  wp_apply wp_string_to_bytes ([].intercalate [go!"http://" ++ u.Host']) as %b1 ⟨Hb1, Hb1cap⟩
  wp_apply wp_string_to_bytes token as %b2 ⟨Hb2, -⟩
  wp_apply (wp_slice_append b1 _ b2 _ (DFrac.own 1)) $$ [Hb1 Hb1cap Hb2] as %b3 ⟨Hb3, -, -⟩
  · iframe
  wp_auto
  ihave #Hfp : isPkgInit (PROP := IProp GF) pkg_id.crypto.fips140 $$ []
  · iPkgInit
  wp_apply (hEn hfips)
  (try wp_auto)
  wp_apply (hSum b3 (DFrac.own 1) _ hfips) $$ [Hb3] as Hb3
  · iframe
  generalize hH : crypto.sha1.sha1 ([].intercalate [go!"http://" ++ u.Host'] ++ token) = H
  have hHl : H.length = 20 := by rw [← hH, membership.sha1_length]
  (try wp_auto)
  -- `copy(hash[:], h[:8])`: the digest's first eight bytes, then the zeros
  have hz : (zero_val (GoArray w8 20)).arr = List.replicate 20 (zero_val w8) := rfl
  ihave Hdst := membership.array_slice0 hash_ptr 20 _ (by decide) $$ hash
  ihave Hsrc := membership.array20_prefix8 h_ptr _ $$ h
  rw [hz]
  wp_apply (wp_slice_copy _ _ _ _ (DFrac.own 1)) $$ [Hdst Hsrc] as %n ⟨-, Hdst, -⟩
  · iframe
  ihave hash := membership.slice0_array hash_ptr 20 _ ⟨by decide, by decide⟩ $$ Hdst
  (try wp_auto)
  -- `binary.BigEndian.Uint64(hash[:8])`
  ihave Hs8 := membership.array20_prefix8 hash_ptr _ $$ hash
  rw [membership.copy8_take _ (by omega)]
  have hl8 : (H.take 8).length = 8 := by rw [List.length_take]; omega
  wp_apply (hU64 _ (H.take 8) [] (DFrac.own 1) hl8) $$ [Hs8] as -
  · rw [List.append_nil]; iframe
  iapply HΦ
  ipureintro
  intro _
  rw [beToU64_eq_fold]
  unfold membership.memberIdOf
  rw [← hH]
  simp [subslice, List.intercalate]

end proof

end EtcdGrove
end Perennial
